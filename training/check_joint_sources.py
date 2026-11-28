"""Measure search order on portable source lemmas; independently replay each success."""
import json
from pathlib import Path
import sys
from verified_cycle import ACTIONS, collect, order
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'prover'))
from experiment import run, source

def main():
    project,out = (Path(value).resolve() for value in sys.argv[1:])
    out.mkdir(parents=True,exist_ok=True)
    probes = json.loads(Path('problems/joint-probes.json').read_text())
    models = {name:json.loads(Path(f'state/{folder}/checkpoint.json').read_text())['model']
              for name,folder in [('old','verified'),('joint','joint')]}
    statements = [p['statement'] for p in probes]
    results = collect(project,statements,[range(len(ACTIONS)) for _ in probes],out,'external_joint')
    report = []
    for i,p in enumerate(probes):
        row = {'name':p['name'],'domain':p['domain']}
        for label,model in models.items():
            ranked = order(model,p['statement'])
            row[label] = None
            for pos,action in enumerate(ranked,1):
                if not results[i,action]:
                    continue
                tag = p['name']+'_'+label
                replay,_ = run(project,out,tag,source(p['statement'],['intros',ACTIONS[action]]))
                if replay['verified']:
                    row[label] = {'attempt':pos,'action':ACTIONS[action]}
                    break
        report.append(row)
    print('JOINT_REPLAY '+json.dumps(report),flush=True)
    (out/'replay.json').write_text(json.dumps(report,indent=2)+'\n')
    if not all(any(r['joint'] for r in report if r['domain']==domain) for domain in ('ns','rh')):
        raise SystemExit('Missing replay in one domain')

if __name__ == '__main__':
    main()
