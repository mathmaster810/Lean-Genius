"""Bounded product-lemma synthesis for trusted Lean statements over the reals."""
import argparse
import ast
import itertools
import math
import re
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path


def add(a, b, scale=1):
    out = a.copy()
    for term, value in b.items():
        out[term] = out.get(term, 0) + scale * value
        if not out[term]:
            del out[term]
    return out


def multiply(a, b):
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            term = tuple(sorted(i + j))
            out[term] = out.get(term, 0) + x * y
    return {k: v for k, v in out.items() if v}


def polynomial(text, variables):
    def parse(node):
        if isinstance(node, ast.Name) and node.id in variables:
            return {(node.id,): 1}
        if isinstance(node, ast.Constant) and type(node.value) is int and 0 <= node.value <= 10000:
            return {(): node.value} if node.value else {}
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return add({}, parse(node.operand), -1)
        if isinstance(node, ast.BinOp):
            a = parse(node.left)
            if isinstance(node.op, ast.Pow):
                exponent = node.right
                if isinstance(exponent, ast.Constant) and type(exponent.value) is int and 0 <= exponent.value <= 4:
                    result = {(): 1}
                    for _ in range(exponent.value):
                        result = bounded_mul(result, a)
                    return result
            elif isinstance(node.op, ast.Mult):
                return bounded_mul(a, parse(node.right))
            elif isinstance(node.op, (ast.Add, ast.Sub)):
                return add(a, parse(node.right), -1 if isinstance(node.op, ast.Sub) else 1)
        raise ValueError("unsupported polynomial expression")

    if not re.fullmatch(r'[A-Za-z0-9_ +*()^\-]+', text) or '**' in text:
        raise ValueError("unsupported expression")
    return parse(ast.parse(text.replace('^', '**').strip(), mode='eval').body)


def bounded_mul(a, b):
    if max(map(len, a), default=0) + max(map(len, b), default=0) > 8 or len(a)*len(b) > 4096:
        raise ValueError("polynomial exceeds search budget")
    return multiply(a, b)


@dataclass
class Fact:
    poly: dict
    proof: str


def multiple(target, direction):
    if direction.keys() != target.keys() or not direction:
        return None
    key = next(iter(direction))
    ratio = Fraction(target[key], direction[key])
    if ratio > 0 and all(target[k] == ratio*v for k, v in direction.items()):
        return ratio
    return None


def certificate(target, facts):
    for fact in facts:
        weight = multiple(target, fact.poly)
        if weight:
            return [(weight, fact)]
    # Solve the two-column coefficient system using a nonsingular 2x2 minor.
    # Check every monomial afterwards, including those absent from the target.
    for a, b in itertools.combinations(facts, 2):
        i = next(iter(a.poly))
        for j in a.poly.keys() | b.poly.keys():
            det = a.poly[i]*b.poly.get(j, 0) - a.poly.get(j, 0)*b.poly.get(i, 0)
            if det:
                x = Fraction(target.get(i, 0)*b.poly.get(j, 0) - target.get(j, 0)*b.poly.get(i, 0), det)
                if x > 0:
                    y = multiple(add(target, a.poly, -x), b.poly)
                    if y:
                        return [(x, a), (y, b)]
                break
    return None


def synthesize(statement):
    """Return a Lean proof script, or None when unsupported or budget exhausted."""
    m = re.fullmatch(r'∀\s*\(([A-Za-z0-9_ ]+)\s*:\s*ℝ\)\s*,\s*(.+)', ' '.join(statement.split()))
    if not m:
        return None
    names = m[1].split()
    parts = m[2].split('→')
    if not (1 <= len(names) <= 8 and len(set(names)) == len(names) and
            len(parts) <= 7 and len(statement) <= 2000):
        return None
    hyp = [f'lgHyp{i}' for i in range(len(parts)-1)]
    if set(names) & set(hyp):
        return None
    try:
        polys = []
        for part in parts:
            left, right = part.split('≤')
            polys.append(add(polynomial(right.strip(), names), polynomial(left.strip(), names), -1))
    except (ValueError, SyntaxError, RecursionError):
        return None
    target = polys.pop()
    generators = [Fact(p, f'(sub_nonneg.mpr {h})') for p, h in zip(polys, hyp)]
    generators.extend(Fact({(x, x): 1}, f'(sq_nonneg {x})') for x in names)
    facts = []
    seen = set()
    def keep(fact):
        key = tuple(sorted(fact.poly.items()))
        if key and key not in seen:
            seen.add(key)
            facts.append(fact)
    keep(Fact({(): 1}, '(zero_le_one : (0 : ℝ) ≤ 1)'))
    for fact in generators:
        keep(fact)
    for size in (2, 3):
        for factors in itertools.combinations_with_replacement(generators, size):
            product = factors[0]
            for factor in factors[1:]:
                try:
                    poly = bounded_mul(product.poly, factor.poly)
                except ValueError:
                    break
                product = Fact(poly, f'(mul_nonneg {product.proof} {factor.proof})')
            else:
                keep(product)
            if len(facts) >= 160:
                break
        if len(facts) >= 160:
            break
    proof = ['intro ' + ' '.join(names + hyp)]
    if not target:
        return proof + ['ring_nf <;> exact le_rfl']
    terms = certificate(target, facts)
    if not terms:
        return None
    # Positive integer weights suffice after clearing the rational denominators.
    denominator = math.lcm(*(w.denominator for w, _ in terms))
    weighted = []
    for weight, fact in terms:
        n = int(denominator * weight)
        weighted.append(fact.proof if n == 1 else
                        f'(mul_nonneg (by norm_num : (0 : ℝ) ≤ {n}) {fact.proof})')
    evidence = weighted[0] if len(weighted) == 1 else f'(add_nonneg {weighted[0]} {weighted[1]})'
    return proof + [f'nlinarith only [{evidence}]']


if __name__ == '__main__':
    from experiment import run, source
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('statement', type=Path)
    parser.add_argument('--project', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    statement = args.statement.read_text().strip()
    tactics = synthesize(statement)
    if not tactics:
        parser.exit(1, 'No certificate in the search budget.\n')
    args.output.mkdir(parents=True, exist_ok=True)
    for tag in ('candidate', 'replay'):
        result, _ = run(args.project.resolve(), args.output, tag, source(statement, tactics))
        if not result['verified']:
            parser.exit(1, f'Lean {tag} failed. See {args.output}/{tag}.log\n')
    print(args.output / 'replay.lean')
