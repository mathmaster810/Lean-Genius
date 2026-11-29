"""Regression checks, with optional old/new Lean replay on three fixed problems."""
import json
import random
import sys
from pathlib import Path
from unittest.mock import patch

from integer_witness import solve_system, synthesize

CASES = [
    '∀ n : ℤ, ∃ x y : ℤ, 34*x + 55*y = n^3 + 7',
    '∀ n : ℤ, ∃ x y : ℤ, 2*x + 3*y = n^2 ∧ x + 2*y = n',
    '∀ m n : ℤ, ∃ x y z : ℤ, 6*x + 10*y + 15*z = n ∧ 2*x + 5*y + 7*z = m',
]


def algebra_checks():
    rng = random.Random(30147)
    for _ in range(1000):
        height, width = rng.randint(1, 5), rng.randint(1, 6)
        matrix = [[rng.randint(-15, 15) for _ in range(width)] for _ in range(height)]
        planted = [rng.randint(-30, 30) for _ in range(width)]
        values = [sum(a*x for a, x in zip(row, planted)) for row in matrix]
        solution = solve_system(matrix, [{(): v} if v else {} for v in values])
        assert solution is not None
        x = [p.get((), 0) for p in solution]
        assert [sum(a*b for a, b in zip(row, x)) for row in matrix] == values
    assert all(synthesize(s) for s in CASES)
    for s in ['∀ n : ℤ, ∃ x : ℤ, 2*x = n', '∃ x : ℤ, x = 1 ∧ x = 2',
              '∃ x : ℤ, x*x = 4', '∀ n : ℕ, ∃ x : ℕ, x = n']:
        assert synthesize(s) is None
    print('1000 generated solvable systems, 3 proof scripts, 4 rejection cases passed')


def compare(project, out):
    import experiment as exp
    root = Path(__file__).resolve().parents[1]
    model = json.loads((root/'state/verified/checkpoint.json').read_text())['model']
    policy = json.loads((root/'state/search/policy.json').read_text())
    engine = (root/'prover/Search.lean').read_text()
    out.mkdir(parents=True, exist_ok=False)
    rows = []
    for i, s in enumerate(CASES):
        with patch.object(exp, 'integer_witness', return_value=None):
            old = exp.enhanced(s, model, policy, engine, project, out, f'old{i}')
        new = exp.enhanced(s, model, policy, engine, project, out, f'new{i}')
        rows.append(dict(statement=s, previous=old, current=new))
        print(i, old['accepted'], new['accepted'], flush=True)
    (out/'comparison.json').write_text(json.dumps(rows, indent=2, ensure_ascii=False))
    assert all(r['current'].get('engine') == 'integer_witness_certificate' and
               r['current']['accepted'] for r in rows)


if __name__ == '__main__':
    algebra_checks()
    if len(sys.argv) == 3:
        compare(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
