"""Replay fixed research examples, and compare a fresh resultant with a direct proof."""
import json
import sys
from pathlib import Path
from unittest.mock import patch

from ideal_certificate import synthesize


CASES = {
    'cubic_discriminant': '∀ (t p q : ℂ), t^3 + p*t + q = 0 → 3*t^2 + p = 0 → 4*p^3 + 27*q^2 = 0',
    'flex_abscissa': '∀ (m y x a b : ℚ), y^2 = x^3 + a*x + b → 2*y*m = 3*x^2 + a → m^2 = 3*x → 3*x^4 + 6*a*x^2 + 12*b*x = a^2',
    'nilpotent_determinant': '∀ (a b c d : ℂ), a^2+b*c = 0 → a*b+b*d = 0 → a*c+c*d = 0 → b*c+d^2 = 0 → a*d-b*c = 0',
    'fresh_resultant': '∀ (t x y : ℚ), t^3 + 9*t - x = 0 → t^2 + 4*t - y + 3 = 0 → x^2 + 12*x*y + 64*x - y^3 - 9*y^2 - 144*y + 540 = 0',
}

# Direct attempt written from the fresh problem before running the synthesizer on it.
DIRECT = ['intro t x y h1 h2',
          'have hx : x = t^3 + 9*t := by linarith only [h1]',
          'have hy : y = t^2 + 4*t + 3 := by linarith only [h2]',
          'rw [hx, hy]', 'ring']


def compare(project, out):
    import experiment as exp
    root = Path(__file__).resolve().parents[1]
    model = json.loads((root/'state/verified/checkpoint.json').read_text())['model']
    policy = json.loads((root/'state/search/policy.json').read_text())
    engine = (root/'prover/Search.lean').read_text()
    out.mkdir(parents=True, exist_ok=False)
    rows = {}
    for name, statement in CASES.items():
        with patch.object(exp, 'ideal_certificate', return_value=None):
            previous = exp.enhanced(statement, model, policy, engine, project, out, name+'_old')
        current = exp.enhanced(statement, model, policy, engine, project, out, name+'_new')
        rows[name] = dict(statement=statement, previous=previous, current=current)
        print(name, previous['accepted'], current['accepted'], flush=True)
    direct = exp.source(CASES['fresh_resultant'], DIRECT)
    direct_checks = [exp.run(project, out, f'direct_{i}', direct)[0] for i in range(2)]
    print('fresh direct proof', [r['verified'] for r in direct_checks], flush=True)
    (out/'comparison.json').write_text(json.dumps(dict(cases=rows, direct=direct_checks), indent=2))
    assert all(r['current'].get('engine') == 'ideal_certificate' and r['current']['accepted']
               for r in rows.values())


if __name__ == '__main__':
    assert all(synthesize(s) for s in CASES.values())
    assert not synthesize('∀ (a b : ℚ), a*b = 0 → a = 0')
    assert not synthesize('∀ (a : ℝ), a^2 = 4 → a = 2')
    assert not synthesize('∀ (a : ℤ), 2*a = 0 → a = 0')
    if len(sys.argv) == 3:
        compare(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
