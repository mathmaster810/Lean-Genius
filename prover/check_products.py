"""Compare an unaided tactic and generated lemmas on identical Lean statements."""
import argparse
import json
from pathlib import Path
from experiment import run, source
from product_certificate import synthesize
from test_product_certificate import CASES

parser = argparse.ArgumentParser()
parser.add_argument('--project', required=True, type=Path)
parser.add_argument('--output', required=True, type=Path)
args = parser.parse_args()
args.output.mkdir(parents=True, exist_ok=True)
rows = []
for name, statement in CASES:
    if name == 'outside':
        continue
    def verify(tag, script):
        return run(args.project.resolve(), args.output, name + '_' + tag, source(statement, script))[0]
    baseline = verify('baseline', ['intros', 'nlinarith'])
    script = synthesize(statement)
    candidate = verify('candidate', script) if script else None
    replay = verify('replay', script) if candidate and candidate['verified'] else None
    rows.append(dict(name=name, baseline=baseline, candidate=candidate, replay=replay))
print(json.dumps(rows, indent=2), flush=True)
(args.output/'results.json').write_text(json.dumps(rows, indent=2))
for row in rows:
    success = bool(row['replay'] and row['replay']['verified'])
    if success != (row['name'] != 'false') or (row['name'] == 'false' and row['baseline']['verified']):
        raise SystemExit('Unexpected result: ' + row['name'])
