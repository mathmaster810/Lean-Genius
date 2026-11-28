"""Audit merged Left to Solve proof files, then learn only from accepted records.

Uses the upstream pinned checker; no credential, lease, submission or proof publication.
Run audit on a disposable runner with read-only credentials, not a trusted workstation.
"""
import argparse
import copy
import hashlib
import json
import math
import os
import random
import re
import subprocess
import time
from collections import Counter
from pathlib import Path

from verified_cycle import ACTIONS, forward, order, update, fuse_models

ROOT = Path(__file__).resolve().parents[1]
def sha(b):
    return hashlib.sha256(b).hexdigest()

def family(pid):
    # Keep all variants and reduction steps of one base problem in the same split.
    return re.split(r"\.variants?\.|\.R\d+|\.", pid, maxsplit=1)[0]

def split(pid):
    n = int(sha(family(pid).encode())[:8],16)%10
    return "test" if n == 0 else "validation" if n == 1 else "train"

def strip_comments(s):
    out=[]; i=depth=0
    while i<len(s):
        if not depth and s.startswith("--",i):
            j=s.find("\n",i)
            i=len(s) if j<0 else j
        elif s.startswith("/-",i):
            depth+=1; i+=2
        elif depth and s.startswith("-/",i):
            depth-=1; i+=2
        else:
            if not depth:
                out.append(s[i])
            elif s[i]=="\n":
                out.append("\n")
            i+=1
    return "".join(out)

def labels(s):
    code=strip_comments(s)
    # Approximate tactic-use labels, not goal-state traces or failed attempts.
    pat=r"(?:\bby\s+|^[ \t]*[·|]?[ \t]*|;\s*|<;>\s*)("+"|".join(ACTIONS)+r")(?![\w.'])"
    return dict(Counter(re.findall(pat,code,re.M)))

def call(cmd,cwd,timeout,env=None):
    try:
        p=subprocess.run(cmd,cwd=cwd,env=env,timeout=timeout,text=True,
                         capture_output=True,errors="replace")
        return p.returncode,p.stdout+"\n"+p.stderr
    except subprocess.TimeoutExpired:
        return 124,"timeout"

def index(repo):
    # All currently merged proofs and reductions, not unproved statements or PRs.
    return sorted(p.relative_to(repo).as_posix() for d in ("proofs","reductions")
                  for p in (repo/d).glob("*.lean") if p.is_file() and not p.is_symlink())

def audit(args):
    repo=args.repo.resolve(); fc=args.fc.resolve(); out=args.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    rev=subprocess.check_output(["git","rev-parse","HEAD"],cwd=repo,text=True).strip()
    paths=index(repo)
    assigned=[p for i,p in enumerate(paths) if i%args.shards==args.shard]
    manifest=out/"manifest.json"
    journal=out/"audit.jsonl"
    old={}
    if journal.exists():
        for line in journal.read_text().splitlines():
            x=json.loads(line)
            if x["revision"]==rev and x["verdict"] in ("accepted","rejected") and (x["verdict"]!="accepted" or x.get("special_answer") or x.get("statement")):
                old[x["path"]]=x
    deadline=time.monotonic()+args.budget
    env={**os.environ,"OMA_FC":str(fc)}
    # Avoid re-auditing unchanged accepted files for this exact pinned snapshot.
    for path in assigned:
        if time.monotonic()+10>=deadline: break
        raw=(repo/path).read_bytes()
        if path in old and old[path]["sha256"]==sha(raw): continue
        pid=Path(path).stem
        row={"revision":rev,"path":path,"id":pid,"sha256":sha(raw),
             "split":split(pid),"verdict":"fault"}
        verdict=out/"verdict-temp.json"; verdict.unlink(missing_ok=True)
        remaining=int(deadline-time.monotonic())
        rc,log=call(["bash","tools/check.sh",path,str(verdict)],repo,min(remaining,3100),env)
        if verdict.exists():
            try:
                v=json.loads(verdict.read_text())
                row.update(verdict=v.get("verdict","fault"),reason=v.get("reason",""),
                           kind=v.get("kind"),type=v.get("type"),polarity=v.get("polarity"),
                           target=v.get("target"),special_answer=bool(v.get("skipAxiomsOf")))
                if rc!=0 and row["verdict"]=="accepted": row["verdict"]="fault"
                if "timeout" in row["reason"].lower(): row["verdict"]="fault"
                if row["verdict"]=="accepted":
                    row["labels"]=labels(raw.decode("utf-8"))
                    code=strip_comments(raw.decode("utf-8"))
                    row["lemma_tokens"] = sorted(set(re.findall(r"\b[A-Za-z_]\w*(?:\.\w+)+",code)))[:256]
                    # Retrieve actual elaborated proposition from the original declaration;
                    # type_of% identifiers alone are not training features.
                    decl=v.get("decl")
                    mod=v.get("imports")
                    theorem=v.get("theorem")
                    direct=(row["type"]=="proof" and decl and mod
                        and re.fullmatch(r"[\w.]+",decl) and re.fullmatch(r"[\w.«»]+",mod))
                    if not row["special_answer"] and (direct or (theorem and re.fullmatch(r"[\w.]+",theorem))):
                        src=fc/f"GeniusType{os.getpid()}.lean"
                        # Steps and reductions require their own already-audited context.
                        text=(f"import {mod}\nset_option pp.width 100000 in\n#check @_root_.{decl}\n"
                              if direct else raw.decode("utf-8")+f"\nset_option pp.width 100000 in\n#check @_root_.{theorem}\n")
                        src.write_text(text,encoding="utf-8")
                        try:
                            remaining=max(1,int(deadline-time.monotonic()))
                            cr,typ=call(["lake","env","lean",src.name],fc,min(90,remaining),env)
                            if cr==0 and typ.strip():
                                row["statement"]=" ".join(typ.split())
                                if direct and row["polarity"]=="disproof":
                                    row["statement"]="¬ ("+row["statement"]+")"
                        finally:
                            src.unlink(missing_ok=True)
            except (ValueError,UnicodeError,OSError) as e:
                row.update(verdict="fault",reason=str(e))
        else:
            row["reason"]="checker timeout or missing verdict"
        # No source code in published model artifacts, but every proof has provenance.
        with journal.open("a",encoding="utf-8") as f:
            f.write(json.dumps(row,ensure_ascii=False)+"\n")
        print(path,row["verdict"],flush=True)
    latest={}
    if journal.exists():
        for line in journal.read_text().splitlines():
            r=json.loads(line)
            if r["revision"]==rev: latest[r["path"]]=r
    manifest.write_text(json.dumps({"revision":rev,"total":len(paths),"shard":args.shard,
        "shards":args.shards,"assigned":assigned,"checked":len(latest),
        "pending":len(set(assigned)-set(latest))},indent=2)+"\n")
    verdict.unlink(missing_ok=True)

def metric(model,rows):
    n=0; top1=top3=0; rr=0.
    for r in rows:
        ranked=[ACTIONS[a] for a in order(model,r["statement"])]
        pos=next(i for i,a in enumerate(ranked) if a in r["labels"])
        n+=1;top1+=pos==0;top3+=pos<3;rr+=1/(1+pos)
    return {"n":n,"top1":top1,"top3":top3,"mrr":rr/max(1,n)}

def train(args):
    out=args.out.resolve();out.mkdir(parents=True,exist_ok=True)
    manifests=[json.loads(p.read_text()) for p in args.audits.rglob("manifest.json")]
    if not manifests: raise ValueError("No audit manifests")
    revs={m["revision"] for m in manifests}
    if len(revs)!=1: raise ValueError("Mixed upstream snapshots")
    rev=revs.pop()
    assigned=set(p for m in manifests for p in m["assigned"])
    total=manifests[0]["total"]
    by_path={}
    for p in args.audits.rglob("audit.jsonl"):
        for line in p.read_text().splitlines():
            r=json.loads(line)
            if r["revision"]==rev and r["path"] in assigned:
                by_path[r["path"]]=r
    # Exact duplicate proof files or printed goals must not leak across splits.
    seen=set();goal_seen=set();rows=[]
    for p,r in sorted(by_path.items()):
        if r["verdict"]!="accepted" or r.get("special_answer"):continue
        s=r.get("statement");lab=r.get("labels",{})
        if not s or not lab:continue
        if r["sha256"] in seen or s in goal_seen:continue
        seen.add(r["sha256"]);goal_seen.add(s);rows.append(r)
    parts={k:[r for r in rows if r["split"]==k] for k in ("train","validation","test")}
    verified=json.loads((ROOT/"state/verified/checkpoint.json").read_text())["model"]
    old=json.loads((ROOT/"state/joint/checkpoint.json").read_text())["model"]
    candidate=copy.deepcopy(old)
    rng=random.Random(20261128)
    # Positive-only imitation. Missing tactics are not false proofs.
    for _ in range(3):
        shuffled=parts["train"].copy();rng.shuffle(shuffled)
        for r in shuffled:
            for a in r["labels"]:
                if a in ACTIONS: update(candidate,r["statement"],ACTIONS.index(a),1,lr=.005/max(1,len(r["labels"])))
    before=fuse_models(verified,old);after=fuse_models(verified,candidate)
    baseval=metric(before,parts["validation"]);newval=metric(after,parts["validation"])
    # Faults and unchecked files are pending, not negative rewards.
    complete=(len(assigned)==total and len(by_path)==total and
              all(r["verdict"] in ("accepted","rejected") for r in by_path.values()))
    promoted=(complete and len(parts["train"])>0 and baseval["n"]>=20
              and (newval["top3"],newval["mrr"])>(baseval["top3"],baseval["mrr"]))
    report={"revision":rev,"source_files":total,"assigned":len(assigned),
            "verdicts":dict(Counter(r["verdict"] for r in by_path.values())),
            "unexamined":total-len(by_path),"neural_samples":len(rows),
            "split_counts":{k:len(v) for k,v in parts.items()},
            "before_validation":baseval,"after_validation":newval,
            "before_test":metric(before,parts["test"]),"after_test":metric(after,parts["test"]),
            "complete":complete,"promoted":promoted,
            "limitations":"Tactic-use imitation from full kernel-checked proofs; not a proof-success benchmark. Answer placeholders and unsupported goal/tactic formats are audited and indexed but not used for neural updates."}
    (out/"report.json").write_text(json.dumps(report,indent=2)+"\n")
    (out/"index.jsonl").write_text("".join(json.dumps(r,ensure_ascii=False)+"\n" for _,r in sorted(by_path.items())))
    if promoted:
        (out/"checkpoint.json").write_text(json.dumps({"model":candidate,"source":rev,
             "base_sha256":sha((ROOT/"state/joint/checkpoint.json").read_bytes()),"report":report},allow_nan=False)+"\n")
    print(json.dumps(report,indent=2))

def main():
    p=argparse.ArgumentParser();sub=p.add_subparsers(dest="cmd",required=True)
    a=sub.add_parser("audit");a.add_argument("--repo",type=Path,required=True);a.add_argument("--fc",type=Path,required=True)
    a.add_argument("--out",type=Path,required=True);a.add_argument("--shard",type=int,required=True)
    a.add_argument("--shards",type=int,default=16);a.add_argument("--budget",type=int,default=2400)
    t=sub.add_parser("train");t.add_argument("--audits",type=Path,required=True);t.add_argument("--out",type=Path,required=True)
    s=sub.add_parser("selftest")
    args=p.parse_args()
    if args.cmd=="audit": audit(args)
    elif args.cmd=="train":train(args)
    else:
        assert labels("-- simp\nby\n  omega\n  /- rfl -/\n  simp only [x]")=={"omega":1,"simp":1}
        assert split("Erdos123.main")==split("Erdos123.main.variants.foo.R1.H2")
        assert split("mse-123")==split("mse-123.R2.H1")
        print("3 ingestion tests passed")
if __name__=="__main__": main()
