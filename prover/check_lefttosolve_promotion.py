"""Compare original and Left to Solve candidate on fixed Lean regression tasks.
No result is called a mathematical breakthrough or a held-out research benchmark.
"""
import argparse
import json
import sys
from pathlib import Path
from solve import make_runner
import time
import experiment as exp
from verified_cycle import fuse_models, classify

ROOT=Path(__file__).resolve().parents[1]
def main():
    p=argparse.ArgumentParser()
    p.add_argument("--project",type=Path,required=True)
    p.add_argument("--candidate",type=Path,required=True)
    p.add_argument("--output",type=Path,required=True)
    args=p.parse_args()
    out=args.output.resolve();out.mkdir(parents=True,exist_ok=True)
    ck=json.loads(args.candidate.read_text())
    if not (ck["report"]["complete"] and ck["report"]["promoted"]):
        raise SystemExit("Candidate has not passed the corpus gate")
    verified=json.loads((ROOT/"state/verified/checkpoint.json").read_text())["model"]
    joint=json.loads((ROOT/"state/joint/checkpoint.json").read_text())["model"]
    models=[fuse_models(verified,m) for m in (joint,ck["model"])]
    engine=(ROOT/"prover/Search.lean").read_text()
    results=[]
    original=exp.run
    try:
        for i,(name,s) in enumerate(exp.BENCH):
            row={"name":name}
            for j,(label,model) in enumerate(zip(("old","new"),models)):
                attempts=[]
                exp.run=make_runner(time.monotonic()+110,attempts,50)
                res=exp.enhanced(s,model,{},engine,args.project.resolve(),out,f"reg_{i}_{j}")
                row[label]={"accepted":bool(res.get("accepted")),"attempts":attempts}
            results.append(row)
    finally:
        exp.run=original
    old=sum(r["old"]["accepted"] for r in results)
    new=sum(r["new"]["accepted"] for r in results)
    passed=old>0 and new>=old and all(not r["old"]["accepted"] or r["new"]["accepted"] for r in results)
    report={"passed":passed,"old":old,"new":new,"total":len(results),"rows":results}
    (out/"regression.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({"passed":passed,"old":old,"new":new,"total":len(results)}))
    if not passed: raise SystemExit(2)
if __name__=="__main__": main()
