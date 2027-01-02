"""Generate a source-guided replay with the two previously trained domains' policy."""
import json
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root/'training'))
from verified_cycle import ACTIONS, order

def generate(repo):
    model = json.loads((root/'state/joint/checkpoint.json').read_text())['model']
    source = (repo/'src/New/Reduction/OneSidedBound.lean').read_text()
    head, body = source.split('theorem grh : DirichletLNonvanishingRightOfHalf := by', 1)
    # Re-elaborate the whole final module so the original New.grh and its
    # downstream corollaries cannot be used by any of the candidate tactics.
    head = head.replace('public import Statements', 'import TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannHypothesis\npublic import Statements')
    lines = []
    count = 0
    for line in body.splitlines():
        if 'by omega' in line or 'by ring' in line:
            # Rank generic arithmetic tactics using the current source line as a
            # proxy for the goal. "done" backtracks on partial progress.
            hint = line.split('by ')[0].strip()
            tactics = [ACTIONS[i] for i in order(model,hint) if ACTIONS[i] in
                       ('omega','ring','linarith','norm_num')]
            term = '(by first ' + ' '.join('| ('+t+' <;> done)' for t in tactics) + ')'
            line, n = re.subn(r'\bby (?:omega|ring)\b',term,line)
            count += n
        lines.append(line)
    if count < 4:
        raise RuntimeError('Unexpected input proof')
    result = head+'theorem geniusHalfPlane : DirichletLNonvanishingRightOfHalf := by\n'+'\n'.join(lines)
    result += """
open DirichletCharacter in
theorem geniusRiemannHypothesis : RiemannHypothesis := by
  apply TauCeti.riemannHypothesis_iff_riemannZeta_ne_zero.mpr
  intro z hz
  by_cases hp : z = 1
  · subst z
    exact riemannZeta_one_ne_zero
  · have nonvanishing := New.geniusHalfPlane 1 1 z hz (Or.inr hp)
    simpa only [LFunction_modOne_eq] using nonvanishing

#print axioms New.geniusHalfPlane
#print axioms geniusRiemannHypothesis
"""
    (repo/'GeniusRH.lean').write_text(result)
    print('Generated arithmetic search sites:', count)

if __name__ == '__main__':
    generate(Path(sys.argv[1]))
