"""Construct polynomial witnesses for constant-coefficient integer systems."""
import re

from product_certificate import add, polynomial


def bezout(a, b):
    r, s, t = a, 1, 0
    other, u, v = b, 0, 1
    while other:
        q = r // other
        r, other = other, r - q * other
        s, u = u, s - q * u
        t, v = v, t - q * v
    return (r, s, t) if r >= 0 else (-r, -s, -t)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def solve_system(matrix, rhs):
    """Maintain all integer solutions x = particular + basis * free variables."""
    n = len(matrix[0])
    basis = [[int(i == j) for i in range(n)] for j in range(n)]
    particular = [{} for _ in range(n)]
    for row, target in zip(matrix, rhs):
        residual = target.copy()
        for a, p in zip(row, particular):
            residual = add(residual, p, -a)
        factors = [dot(row, col) for col in basis]
        if not any(factors):
            if residual:
                return None
            continue
        for j in range(1, len(basis)):
            a, b = factors[0], factors[j]
            if b == 0:
                continue
            g, s, t = bezout(a, b)
            left, right = basis[0], basis[j]
            basis[0] = [s*x + t*y for x, y in zip(left, right)]
            basis[j] = [(-b//g)*x + (a//g)*y for x, y in zip(left, right)]
            factors[0], factors[j] = g, 0
        divisor = factors[0]
        if any(value % divisor for value in residual.values()):
            return None
        quotient = {m: v//divisor for m, v in residual.items()}
        pivot = basis.pop(0)
        particular = [add(p, quotient, a) for p, a in zip(particular, pivot)]
        if any(abs(v).bit_length() > 256 for col in basis for v in col):
            return None
    # Check every reconstructed identity before emitting a Lean candidate.
    for row, target in zip(matrix, rhs):
        actual = {}
        for a, p in zip(row, particular):
            actual = add(actual, p, a)
        if actual != target:
            return None
    return particular


def synthesize(statement):
    if len(statement) > 1200 or '∃' not in statement:
        return None
    rest = statement.strip()
    groups = {'∀': [], '∃': []}
    for quantifier, names in groups.items():
        binder = quantifier + r'\s*(\()?\s*([A-Za-z][A-Za-z0-9_]*(?:\s+[A-Za-z][A-Za-z0-9_]*)*)\s*:\s*(?:ℤ|Int)\s*(?(1)\))\s*,\s*'
        while match := re.match(binder, rest):
            names.extend(match[2].split())
            rest = rest[match.end():]
    params, unknowns = groups.values()
    variables = params + unknowns
    if not unknowns or len(variables) > 12 or len(set(variables)) != len(variables):
        return None
    matrix, rhs = [], []
    equations = rest.split('∧')
    if len(equations) > 8:
        return None
    try:
        for equation in equations:
            left, right = equation.split('=')
            diff = add(polynomial(left, variables), polynomial(right, variables), -1)
            matrix.append([diff.pop((x,), 0) for x in unknowns])
            if any(x in unknowns for m in diff for x in m):
                return None
            rhs.append({m: -v for m, v in diff.items()})
    except (ValueError, SyntaxError, RecursionError):
        return None
    witnesses = solve_system(matrix, rhs)
    if witnesses is None:
        return None
    def term(poly):
        return ' + '.join(' * '.join([f'({v} : ℤ)', *m]) for m, v in sorted(poly.items())) or '(0 : ℤ)'
    lines = ['intro ' + ' '.join(params)] if params else []
    lines.append('refine ⟨' + ', '.join([*(term(p) for p in witnesses), *(['?_'] * len(equations))]) + '⟩')
    lines.append('all_goals ring')
    return lines
