"""Paired Lean replay with the previous synthesizer and unchanged general search."""
import argparse
import importlib.util
import json
from pathlib import Path
import sys
from unittest.mock import patch
import experiment
from test_square_certificate import CASES

def main():
    parser = argparse.ArgumentParser()
    for flag in ('previous', 'project', 'output'):
        parser.add_argument('--'+flag, type=Path, required=True)
    args = parser.parse_args()
    spec = importlib.util.spec_from_file_location('previous_products', args.previous)
    previous = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = previous
    spec.loader.exec_module(previous)
    root = Path(__file__).resolve().parents[1]
    engine = (root/'prover/Search.lean').read_text()
    model = json.loads((root/'state/verified/checkpoint.json').read_text())['model']
    policy = json.loads((root/'state/search/policy.json').read_text())
    args.output.mkdir(parents=True, exist_ok=True)
    rows = []
    strategies = [('previous', previous.synthesize), ('current', experiment.synthesize)]
    for index, (name, statement) in enumerate(CASES.items()):
        row = {'id': name}
        for label, solver in (strategies if index % 2 == 0 else reversed(strategies)):
            with patch.object(experiment, 'synthesize', solver):
                result = experiment.enhanced(statement, model, policy, engine, args.project.resolve(),
                                             args.output, name+'_'+label)
            row[label] = result
        rows.append(row)
        print(name, row['previous']['accepted'], row['current']['accepted'], flush=True)
    (args.output/'paired.json').write_text(json.dumps(rows, indent=2))
    if not all(row['current']['accepted'] for row in rows):
        raise SystemExit('Incomplete Lean replay')

if __name__ == '__main__':
    main()
