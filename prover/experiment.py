"""CPU-only independent proof search and replay benchmark. Standard library only."""
import argparse
import json
import math
import re
import subprocess
import sys
import time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"training"))
from verified_cycle import ACTIONS, init, order, classify
from problem_pool import load_pool, digest
from product_certificate import synthesize
from ideal_certificate import synthesize as ideal_certificate
from integer_witness import synthesize as integer_witness

EXTRA=("assumption","constructor","intro","left","right","symm","simp_all","ring_nf",
       "push_neg","field_simp","solve_by_elim","exact?","apply?")
# No reference proof or theorem-specific tactic in the input.
# Fixed held-out families; never used to update the ranking.
BENCH=[
("logic","∀ (P Q R : Prop), (P → Q) → (Q → R) → P → R"),
("sets","∀ (α : Type) (s t u : Set α), s ⊆ t → t ⊆ u → s ⊆ u"),
("group","∀ (G : Type) [Group G] (a b : G), a * b * b⁻¹ = a"),
("lists","∀ (α : Type) (xs : List α), xs.reverse.reverse = xs"),
("numbertheory","∀ (a b : ℕ), Nat.gcd a b = Nat.gcd b a"),
("analysis","∀ (x : ℝ), 0 ≤ |x|"),
("algebra","∀ (x y : ℝ), x ≠ 0 → (x*y)/x = y"),
("witness","∀ (n : ℕ), ∃ m : ℕ, m > n"),
]
def rank(model,s,policy):
    original=[ACTIONS[i] for i in order(model,s)]
    names=list(dict.fromkeys(["assumption"]+original+list(EXTRA)))
    if "fusion" in model:
        # Do not bury either expert's top tactics with legacy single-model statistics.
        return names
    # Small learned ordering adjustment for previously successful search actions.
    # Smoothed success estimate; unseen actions retain the original prior.
    stats=policy.get("actions",{})
    def score(t):
        h=stats.get(t,{"wins":0,"tries":0})
        prior=1-names.index(t)/len(names)
        return (h["wins"]+4*prior)/(h["tries"]+4)
    return sorted(names,key=lambda t:-score(t))

def source(s,tactics,engine=None):
    start="import Mathlib\nopen BigOperators Real Nat Topology Rat\n"
    if engine:
        start=engine+"\nopen BigOperators Real Nat Topology Rat\n"
    start+="set_option maxHeartbeats 350000\nset_option maxRecDepth 1000\n"
    return start+"theorem GeniusTarget : "+s+" := by\n  "+"\n  ".join(tactics)+"\n#print axioms GeniusTarget\n"

def run(project,out,tag,src):
    path=project/"GeniusSingle.lean"
    path.write_text(src,encoding="utf-8")
    now=time.monotonic()
    try:
        p=subprocess.run(["lake","env","lean",path.name],cwd=project,capture_output=True,
                         text=True,timeout=50)
        log=p.stdout+"\n"+p.stderr
        ok=p.returncode==0 and classify(log,"GeniusTarget") is True and "declaration uses 'sorry'" not in log
        status="verified" if ok else "failed"
    except subprocess.TimeoutExpired:
        log="Per-attempt timeout"; ok=False; status="timeout"
    elapsed=round(time.monotonic()-now,3)
    (out/(tag+".lean")).write_text(src,encoding="utf-8")
    (out/(tag+".log")).write_text(log,encoding="utf-8")
    return {"verified":ok,"status":status,"seconds":elapsed},log

def baseline(s,model,project,out,tag):
    names=[ACTIONS[i] for i in order(model,s)]
    script=["intros","first"]+["  | "+t+" <;> done" for t in names]
    return run(project,out,tag,source(s,script))[0]

def enhanced(s,model,policy,engine,project,out,tag):
    for family, builder in (("integer_witness", integer_witness), ("product", synthesize), ("ideal", ideal_certificate)):
        certificate = builder(s)
        if not certificate:
            continue
        script = source(s, certificate)
        result, _ = run(project, out, tag+"_"+family, script)
        if result["verified"]:
            replay, _ = run(project, out, tag+"_"+family+"_replay", script)
            if replay["verified"]:
                # This symbolic action is independent of the tactic-ranking model.
                return {**result, "accepted":True, "replay":True, "trace":[],
                        "engine":family+"_certificate", "replay_seconds":replay["seconds"],
                        "proof_file":tag+"_"+family+"_replay.lean"}
    names=rank(model,s,policy)
    terms=", ".join('("'+t+'", (← '+chr(96)+'(tactic| '+t+')))' for t in names)
    # Construct a trusted, generic tactic using a fixed vocabulary, not input code.
    declaration='elab "genius_prove" : tactic => do\n  Genius.solve ['+terms+']\n'
    result,log=run(project,out,tag,source(s,["intros","genius_prove"],engine+declaration))
    trace=re.search(r"GENIUS_TRACE ([a-zA-Z0-9_?,]+); remaining=(\d+)",log)
    result["trace"]=trace[1].split(",") if trace else []
    if result["verified"] and trace and all(t in names or t in ("intro","constructor") for t in result["trace"]):
        replay_src=source(s,["intros"]+result["trace"])
        replay,_=run(project,out,tag+"_replay",replay_src)
        result["replay"]=replay["verified"]
        result["replay_seconds"]=replay["seconds"]
        if replay["verified"]:
            result["proof_file"]=tag+"_replay.lean"
    else:
        result["replay"]=False
    # Only a standalone replay earns a training reward.
    result["accepted"]=result["verified"] and result["replay"]
    return result

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--project",type=Path,required=True)
    p.add_argument("--checkpoint",type=Path,required=True)
    p.add_argument("--queue",type=Path,required=True)
    p.add_argument("--state",type=Path,required=True)
    p.add_argument("--output",type=Path,required=True)
    args=p.parse_args()
    project=args.project.resolve(); out=args.output.resolve(); state=args.state.resolve()
    out.mkdir(parents=True,exist_ok=True); state.mkdir(parents=True,exist_ok=True)
    model=json.loads(args.checkpoint.read_text())["model"] if args.checkpoint.exists() else init()
    engine=(Path(__file__).parent/"Search.lean").read_text(encoding="utf-8")
    (project/"GeniusEngine.lean").write_text(engine,encoding="utf-8")
    check=subprocess.run(["lake","env","lean","GeniusEngine.lean"],cwd=project,capture_output=True,text=True,timeout=120)
    (out/"engine.log").write_text(check.stdout+"\n"+check.stderr)
    if check.returncode: raise RuntimeError("Lean search engine failed compilation")
    # Fail closed on false propositions or sorry.
    for i,(s,proof,expected) in enumerate([("True",["exact True.intro"],True),("False",["sorry"],False)]):
        result,_=run(project,out,"health_"+str(i),source(s,proof))
        if result["verified"]!=expected: raise RuntimeError("Audit health check failed")
    policyfile=state/"policy.json"
    policy=json.loads(policyfile.read_text()) if policyfile.exists() else {"round":0,"actions":{},"solved":{}}
    # First evaluate a frozen policy on separate, fixed theorem families.
    tests=[]
    for name,s in BENCH:
        b=baseline(s,model,project,out,"test_"+name+"_base")
        e=enhanced(s,model,policy,engine,project,out,"test_"+name+"_search")
        tests.append({"id":name,"baseline":b,"search":e})
    # Training exclusively on the supplied queue; never use benchmark outcomes to fit.
    rows,_=load_pool(args.queue)
    testhash={digest(s) for _,s in BENCH}
    train=[]
    for row in rows:
        h=row["sha256"]
        if h in testhash or h in policy["solved"]: continue
        if len(train)>=4: break
        e=enhanced(row["statement"],model,policy,engine,project,out,"train_"+row["id"])
        train.append({"id":row["id"],"statement_hash":h,"search":e})
        if e["accepted"]:
            for t in set(e["trace"]):
                record=policy["actions"].setdefault(t,{"wins":0,"tries":0})
                record["wins"]+=1; record["tries"]+=1
            policy["solved"][h]=row["id"]
            proofdir=state/"proofs"; proofdir.mkdir(exist_ok=True)
            (proofdir/(h+".lean")).write_text((out/e["proof_file"]).read_text(encoding="utf-8"),encoding="utf-8")
    policy["round"]+=1
    report={"round":policy["round"],"baseline_solved":sum(t["baseline"]["verified"] for t in tests),
            "search_replayed":sum(t["search"]["accepted"] for t in tests),
            "combined_solved":sum(t["baseline"]["verified"] or t["search"]["accepted"] for t in tests),
            "total":len(tests),"tests":tests,"training":train,"cumulative_search_solved":len(policy["solved"]),
            "method":"bounded depth-first AND/OR search, goal structure, Lean premise search, replay, success-frequency ranking",
            "limitations":"Small self-authored fixed regression suite; not an independent general-math benchmark. New search has additional compute; no MCTS or new neural gradient updates in this module."}
    policyfile.write_text(json.dumps(policy,indent=2)+"\n",encoding="utf-8")
    (state/"latest-report.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(report,indent=2))
if __name__=="__main__": main()
