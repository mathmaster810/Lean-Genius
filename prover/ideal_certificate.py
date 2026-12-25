"""Bounded Buchberger search with exact certificates over rational coefficients."""
from collections import deque
from fractions import Fraction
import re
import time

from product_certificate import polynomial, add


class BudgetExceeded(Exception):
    pass


def shifted(poly, shift, factor):
    return {tuple(a+b for a, b in zip(m, shift)): factor*c for m, c in poly.items()}


def subtract_multiple(row, divisor, shift, factor):
    return [add(p, shifted(q, shift, factor), -1) for p, q in zip(row, divisor)]


def quotient(a, b):
    m = tuple(x-y for x, y in zip(a, b))
    return m if min(m) >= 0 else None


def reduce_row(row, basis, deadline):
    # Reducing only leading terms suffices for Buchberger completion and membership.
    while row[0]:
        if time.monotonic() > deadline or sum(map(len, row)) > 2048:
            raise BudgetExceeded
        m = max(row[0])
        if sum(m) > 48 or any(abs(c).numerator.bit_length() + c.denominator.bit_length() > 512
                              for c in row[0].values()):
            raise BudgetExceeded
        for lead, divisor in basis:
            shift = quotient(m, lead)
            if shift is not None:
                row = subtract_multiple(row, divisor, shift, row[0][m])
                break
        else:
            break
    return row


def search(generators, target, zero):
    deadline = time.monotonic() + 1.5
    basis, pairs = [], deque()
    def insert(row):
        row = reduce_row(row, basis, deadline)
        if not row[0]:
            return
        lead = max(row[0])
        scale = Fraction(1, row[0][lead])
        row = [{m: c*scale for m, c in p.items()} for p in row]
        for i, (other, _) in enumerate(basis):
            if any(min(x,y) for x,y in zip(lead, other)):
                pairs.append((i, len(basis)))
        basis.append((lead, row))
        if len(basis) > 80:
            raise BudgetExceeded

    for i, g in enumerate(generators):
        insert([g] + [{zero: 1} if i == j else {} for j in range(len(generators))])
    targets = [target]
    for _ in range(3):
        old = targets[-1]
        if len(old)*len(target) > 1024:
            break
        power = {}
        for m, c in target.items():
            power = add(power, shifted(old, m, c))
        targets.append(power)
    while True:
        for exponent, power in enumerate(targets, 1):
            row = reduce_row([power] + [{} for _ in generators], basis, deadline)
            if not row[0]:
                return exponent, [{m: -c for m,c in p.items()} for p in row[1:]]
        if not pairs:
            return None
        i, j = pairs.popleft()
        a, left = basis[i]
        b, right = basis[j]
        common = tuple(map(max, a, b))
        lhs = [shifted(p, quotient(common, a), 1) for p in left]
        insert(subtract_multiple(lhs, right, quotient(common, b), 1))


def synthesize(statement):
    if len(statement) > 1200 or '→' not in statement or '∃' in statement:
        return None
    binder = re.fullmatch(r'∀\s*\(([a-zA-Z][\w ]*)\s*:\s*(ℚ|ℝ|ℂ)\)\s*,\s*(.+)', statement)
    if not binder:
        return None
    names, field, body = binder[1].split(), binder[2], binder[3]
    parts = body.split('→')
    if (not 1 <= len(names) <= 8 or len(set(names)) != len(names) or
            any(x.startswith('lgIdeal') for x in names) or not 2 <= len(parts) <= 9):
        return None
    try:
        polys = []
        for part in parts:
            left, right = part.split('=')
            diff = add(polynomial(left, names), polynomial(right, names), -1)
            polys.append({tuple(m.count(x) for x in names): c for m,c in diff.items()})
        if not polys[-1]:
            return None
        result = search(polys[:-1], polys[-1], (0,)*len(names))
    except (ValueError, SyntaxError, RecursionError, BudgetExceeded):
        return None
    if result is None:
        return None
    exponent, coefficients = result
    hyps = [f'lgIdealH{i}' for i in range(len(coefficients))]
    summands = []
    for h, poly in zip(hyps, coefficients):
        if poly:
            terms = []
            for m,c in sorted(poly.items()):
                factors = [f'({c.numerator} : {field})']
                if c.denominator != 1:
                    factors[0] = f'({factors[0]} / {c.denominator})'
                factors.extend(f'{x}^{d}' for x,d in zip(names,m) if d)
                terms.append(' * '.join(factors))
            summands.append('(' + ' + '.join(terms) + ') * ' + h)
    if not summands:
        return None
    proof = ['intro ' + ' '.join(names + hyps)]
    combo = 'linear_combination ' + ' + '.join(summands)
    if exponent == 1:
        return proof + [combo]
    return proof + ['by_contra lgIdealNonzero',
        f'have lgIdealPower : (({left.strip()}) - ({right.strip()}))^{exponent} = 0 := by',
        '  ' + combo, f'exact (pow_ne_zero {exponent} (sub_ne_zero.mpr lgIdealNonzero)) lgIdealPower']
