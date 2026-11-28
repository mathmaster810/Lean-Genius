"""Paired comparison of two search engines using the same action policy and time limit."""
import json, re, argparse
from pathlib import Path
from experiment import BENCH, source, run, rank
from verified_cycle import init
from problem_pool import load_pool, digest

EXTRA_BENCH=[
("divisibility","∀ (a b c : ℕ), a ∣ b → b ∣ c → a ∣ c"),
("subset_inter","∀ (α : Type) (s t : Set α), s ∩ t ⊆ s"),
("injective","∀ (α β γ : Type) (f : α → β) (g : β → γ), Function.Injective f → Function.Injective g → Function.Injective (g ∘ f)"),
("inverse","∀ (G : Type) [Group G] (a b : G), (a*b)⁻¹ = b⁻¹*a⁻¹"),
("ineq","∀ (x y : ℝ), 0 ≤ x → x ≤ y → x^2 ≤ y^2"),
("fraction","∀ (x y : ℝ), x ≠ 0 → y ≠ 0 → x/y * y/x = 1"),
("union","∀ (α : Type) (s t : Set α), s ∪ t = t ∪ s"),
("logic_pair","∀ (P Q R : Prop), (P → Q) → (P → R) → P → Q ∧ R"),
]
def search(s,names,engine,namespace,project,out,tag):
    terms=", ".join('("'+t+'", (← '+chr(96)+'(tactic| '+t+')))' for t in names)
    decl='elab "genius_prove" : tactic => do\n  '+namespace+'.solve ['+terms+']\n'
    r,log=run(project,out,tag,source(s,["intros","genius_prove"],engine+"\n"+decl))
    trace=re.search(r"GENIUS_TRACE ([a-zA-Z0-9_?,]+); remaining=(\d+)",log)
    stats=re.search(r"GENIUS_STATS attempts=(\d+) expanded=(\d+) duplicates=(\d+)",log)
    r["trace"]=trace[1].split(",") if trace else []
    r["stats"]=dict(zip(("attempts","expanded","duplicates"),map(int,stats.groups()))) if stats else None
    r["accepted"]=False
    if r["verified"] and trace and all(t in names or t in ("intro","constructor") for t in r["trace"]):
        replay,_=run(project,out,tag+"_replay",source(s,["intros"]+r["trace"]))
        r["accepted"]=replay["verified"]
        r["replay_seconds"]=replay["seconds"]
        if r["accepted"]: r["proof_file"]=tag+"_replay.lean"
    return r

def main():
    ap=argparse.ArgumentParser()
    for k in ("project","checkpoint","queue","state","output"):
        ap.add_argument("--"+k,type=Path,required=True)
    args=ap.parse_args()
    project=args.project.resolve(); out=args.output.resolve(); state=args.state.resolve()
    out.mkdir(parents=True,exist_ok=True); state.mkdir(parents=True,exist_ok=True)
    model=json.loads(args.checkpoint.read_text())["model"] if args.checkpoint.exists() else init()
    base=(Path(__file__).parent/"Search.lean").read_text()
    frontier=(Path(__file__).parent/"Frontier.lean").read_text()
    # Equalize explicit branching budget, depth and heartbeat cap; still measure actual wall time.
    base=base.replace("search ranked 5 96","search ranked 8 128")
    for name,engine,ns in (("dfs",base,"Genius"),("frontier",frontier,"GeniusFrontier")):
        r=search("True",["rfl","simp","exact?"],engine,ns,project,out,"health_"+name)
        if not r["accepted"]: raise RuntimeError(name+" compile or positive verification failed")
        r=search("False",["rfl","simp","exact?"],engine,ns,project,out,"negative_"+name)
        if r["verified"]: raise RuntimeError(name+" accepted False")
    policyfile=state/"policy.json"
    policy=json.loads(policyfile.read_text()) if policyfile.exists() else {"round":0,"actions":{},"solved":{}}
    tests=[]
    allbench=BENCH+EXTRA_BENCH
    # Existing eight and eight new family-level regression examples; never train on either.
    for ident,s in allbench:
        names=rank(model,s,{})
        a=search(s,names,base,"Genius",project,out,"test_"+ident+"_dfs")
        b=search(s,names,frontier,"GeniusFrontier",project,out,"test_"+ident+"_frontier")
        tests.append({"id":ident,"dfs":a,"frontier":b})
    train=[]
    rows,_=load_pool(args.queue)
    holdout={digest(s) for _,s in allbench}
    for row in rows:
        h=row["sha256"]
        if h in holdout or h in policy["solved"]: continue
        if len(train)>=3: break
        names=rank(model,row["statement"],policy)
        b=search(row["statement"],names,frontier,"GeniusFrontier",project,out,"train_"+row["id"])
        train.append({"id":row["id"],"result":b})
        if b["accepted"]:
            for t in set(b["trace"]):
                x=policy["actions"].setdefault(t,{"wins":0,"tries":0})
                x["wins"]+=1; x["tries"]+=1
            policy["solved"][h]=row["id"]
            proofdir=state/"proofs"; proofdir.mkdir(exist_ok=True)
            (proofdir/(h+".lean")).write_text((out/b["proof_file"]).read_text())
    policy["round"]+=1
    report={"round":policy["round"],"total":len(tests),
        "dfs_solved":sum(t["dfs"]["accepted"] for t in tests),
        "frontier_solved":sum(t["frontier"]["accepted"] for t in tests),
        "union_solved":sum(t["dfs"]["accepted"] or t["frontier"]["accepted"] for t in tests),
        "dfs_seconds":round(sum(t["dfs"]["seconds"] for t in tests),3),
        "frontier_seconds":round(sum(t["frontier"]["seconds"] for t in tests),3),
        "tests":tests,"training":train,"cumulative_solved":len(policy["solved"]),
        "method":"bounded best-first AND/OR state search; approximate transposition deduplication; fixed structural value heuristic; verified replay",
        "limitations":"Not MCTS or learned value network. Fixed small regression suite; approximate state keys may prune useful paths. Same nominal limits do not guarantee equal CPU work."}
    policyfile.write_text(json.dumps(policy,indent=2)+"\n")
    (state/"latest-report.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))
if __name__=="__main__": main()
