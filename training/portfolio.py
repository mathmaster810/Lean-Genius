"""Learn a CPU-only portfolio of compositional Lean tactics from checked outcomes."""
import argparse, hashlib, json, math, random, sys, time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"prover"))
from experiment import run, source
from verified_cycle import ACTIONS, forward, init, sigmoid, run_batch
from problem_pool import load_pool, digest

STRATEGIES=list(ACTIONS)+[
    "assumption","simp_all","exact?","solve_by_elim","apply?","fun_prop",
    "constructor <;> aesop","constructor <;> nlinarith",
    "field_simp at * <;> nlinarith","field_simp <;> ring",
    "subst_vars <;> norm_num <;> ring",
    "ring_nf at * <;> nlinarith","simp_all <;> omega",
    "push_neg at * <;> omega","ext <;> simp",
    "by_contra! h <;> nlinarith","norm_num at * <;> aesop",
    "constructor <;> first | assumption | omega | nlinarith | aesop",
]
# Original regression statements, not claimed to be open research problems.
# No problem-specific tactics. These are excluded from training.
BENCH=[
("real_fraction","∀ (x y : ℝ), x ≠ 0 → y ≠ 0 → (x / y) * (y / x) = 1"),
("complex_product","∀ (z w : ℂ), z = 1 + Complex.I → w = 1 - Complex.I → z*w = 2"),
("integer_bounds","∀ (a b : ℤ), a ≤ b → a - 1 < b + 1 ∧ a + 2 ≤ b + 2"),
("square_bound","∀ (x y : ℝ), x^2 + y^2 ≤ 1 → x*y ≤ 1/2"),
("group_cancel","∀ (G : Type) [Group G] (a b c : G), a*b = a*c → b = c"),
("set_image","∀ (α β : Type) (f : α → β) (s t : Set α), s ⊆ t → f '' s ⊆ f '' t"),
("function_cont","∀ (f g : ℝ → ℝ), Continuous f → Continuous g → Continuous (fun x => f x + g x)"),
("logic_nested","∀ (P Q R S : Prop), (P → Q) → (Q → R) → (R → S) → P → Q ∧ S"),
]
DIM=65
def features(s):
    # Hashed local character n-grams; no language model or remote retrieval.
    out=[0.0]*DIM; out[0]=1.0
    for i in range(len(s)-1):
        h=hashlib.blake2b(s[i:i+2].encode(),digest_size=2).digest()
        k=1+int.from_bytes(h,"big")%(DIM-1)
        out[k]+=1
    scale=max(1.,math.sqrt(sum(x*x for x in out[1:])))
    return [1.]+[v/scale for v in out[1:]]
def weights():
    return [[0.0]*DIM for _ in STRATEGIES]
def predict(w,s,i,old):
    x=features(s)
    # Retain old neural policy as a prior for the original single tactics.
    prior=forward(old,s)[2][i] if i<len(ACTIONS) else .25
    p=max(.01,min(.99,prior))
    return sigmoid(math.log(p/(1-p))+sum(a*b for a,b in zip(w[i],x)))
def ranking(w,s,old,allowed=None):
    pool=range(len(STRATEGIES)) if allowed is None else allowed
    return sorted(pool,key=lambda i:(-predict(w,s,i,old),i))
def update(w,s,i,r,old):
    x=features(s); err=r-predict(w,s,i,old)
    for j,v in enumerate(x): w[i][j]+=.12*(err*v-.005*w[i][j])
def attempt(project,out,tag,s,i):
    # Each attempt gets a fresh Lean process and standalone theorem.
    result,_=run(project,out,tag,source(s,["intros",STRATEGIES[i]]))
    return {"strategy":i,"tactic":STRATEGIES[i],**result}
def episode(project,out,tag,s,choices,deadline):
    logs=[]
    for i in choices:
        if time.monotonic()+55>deadline: break
        a=attempt(project,out,tag+"_"+str(i),s,i)
        logs.append(a)
        if a["verified"]:
            # Replay the same proof independently; never accept a search-only claim.
            r=attempt(project,out,tag+"_replay",s,i)
            a["replay"]=r["verified"]
            if a["replay"]: return {"solved":True,"attempts":logs,"proof_file":tag+"_replay.lean"}
    return {"solved":False,"attempts":logs,"budget_exhausted":len(logs)<len(choices)}
def main():
    p=argparse.ArgumentParser()
    for k in ("project","checkpoint","queue","extra","state","output"):
        p.add_argument("--"+k,type=Path,required=True)
    a=p.parse_args(); project=a.project.resolve(); out=a.output.resolve(); state=a.state.resolve()
    out.mkdir(parents=True,exist_ok=True); state.mkdir(parents=True,exist_ok=True)
    old=json.loads(a.checkpoint.read_text())["model"] if a.checkpoint.exists() else init()
    # Negative health check is independent of training.
    for i,(s,t,expected) in enumerate([("True","exact True.intro",True),("False","sorry",False)]):
        r,_=run(project,out,"health_"+str(i),source(s,[t]))
        if r["verified"]!=expected: raise RuntimeError("Kernel audit check failed")
    ck=state/"checkpoint.json"
    prev=json.loads(ck.read_text()) if ck.exists() else {"round":0,"weights":weights(),"solved":{}}
    w=prev["weights"]
    if len(w)!=len(STRATEGIES) or any(len(row)!=DIM for row in w):
        raise RuntimeError("Incompatible portfolio checkpoint")
    if ck.exists() and prev.get("strategies")!=STRATEGIES: raise RuntimeError("Strategy order mismatch")
    candidate=json.loads(json.dumps(w))
    rnd=random.Random(prev["round"]+100)
    deadline=time.monotonic()+840
    train=[]; experience=[]
    replayfile=state/"experience.jsonl"
    replay_buffer={}
    if replayfile.exists():
        for line in replayfile.read_text().splitlines():
            item=json.loads(line)
            if item.get("split")=="train" and item.get("statement_hash")==digest(item["statement"]) and item.get("reward") in (0,1) and 0<=item["strategy"]<len(STRATEGIES) and item.get("tactic")==STRATEGIES[item["strategy"]] and (item["reward"]==0 or item.get("replay_verified") is True):
                replay_buffer[(item["statement_hash"],item["strategy"])]=item
    rows=load_pool(a.queue)[0]+load_pool(a.extra)[0]
    holdout={digest(s) for _,s in BENCH}
    # Check well-formedness without accepting a sorry proof.
    check=run_batch(project,[(s,"sorry") for _,s in BENCH],out,"external_portfolio_benchcheck",preflight=True)
    if not all(check): raise RuntimeError("Benchmark elaboration failed")
    check=run_batch(project,[(r["statement"],"sorry") for r in rows],out,"external_portfolio_traincheck",preflight=True)
    rejected=[r["id"] for r,ok in zip(rows,check) if not ok]
    rows=[r for r,ok in zip(rows,check) if ok]
    seen=set()
    for row in sorted(rows,key=lambda r:(r["sha256"] in prev["solved"],-r["difficulty"],r["id"])):
        h=row["sha256"]; s=row["statement"]
        if h in holdout or h in seen: continue
        if len(train)>=6 or time.monotonic()+110>deadline-400: break
        seen.add(h)
        ranked=ranking(candidate,s,old)
        # Explicit exploration of multi-tactic combinations.
        combos=[i for i in ranked if i>=len(ACTIONS)+6]
        choices=list(dict.fromkeys([ranked[0],combos[0],rnd.choice(combos),ranked[1]]))
        e=episode(project,out,"train_"+row["id"],s,choices,deadline-400)
        train.append({"id":row["id"],"result":e})
        for log in e["attempts"]:
            if log["status"]=="timeout": continue
            if log["verified"] and not log.get("replay"): continue
            reward=int(log["verified"] and log.get("replay",False))
            experience.append((s,log["strategy"],reward))
            key=(h,log["strategy"])
            item={"statement":s,"statement_hash":h,"strategy":log["strategy"],"tactic":log["tactic"],"reward":reward,"replay_verified":bool(log.get("replay",False)),"seconds":log["seconds"],"split":"train","round":prev["round"]+1,"problem_id":row["id"]}
            if key not in replay_buffer or reward>=replay_buffer[key]["reward"]:
                replay_buffer[key]=item
        if e["solved"]:
            prev["solved"][h]=row["id"]
            proofdir=state/"proofs"; proofdir.mkdir(exist_ok=True)
            (proofdir/(h+".lean")).write_text((out/e["proof_file"]).read_text())
    # Deduplicate and retain successful experience across runs; never replay holdout.
    eligible=[v for v in replay_buffer.values() if v["statement_hash"] not in holdout]
    eligible.sort(key=lambda v:(-v["reward"],-v["round"],v["statement_hash"],v["strategy"]))
    eligible=eligible[:2048]
    positives=[v for v in eligible if v["reward"]==1]
    negatives=[v for v in eligible if v["reward"]==0]
    sample=positives[:256]+rnd.sample(negatives,min(len(negatives),max(32,4*len(positives))))
    for _ in range(12):
        rnd.shuffle(sample)
        for v in sample: update(candidate,v["statement"],v["strategy"],v["reward"],old)
    replayfile.write_text("".join(json.dumps(v,ensure_ascii=False)+"\n" for v in eligible),encoding="utf-8")
    # Matched top-3, same Lean limits, same statements. No fitting on these.
    tests=[]
    for ident,s in BENCH:
        if time.monotonic()+110>deadline: break
        b=episode(project,out,"test_"+ident+"_old",s,ranking(w,s,old,range(len(ACTIONS)))[:3],deadline)
        n=episode(project,out,"test_"+ident+"_new",s,ranking(candidate,s,old)[:3],deadline)
        if b.get("budget_exhausted") or n.get("budget_exhausted"): break
        tests.append({"id":ident,"old":b,"new":n})
    # This fixed suite is a regression gate, not a blind generalization benchmark.
    b=sum(t["old"]["solved"] for t in tests); n=sum(t["new"]["solved"] for t in tests)
    promoted=len(tests)==len(BENCH) and n>=b and bool(experience)
    selected=candidate if promoted else w
    report={"round":prev["round"]+1,"training":train,"observed_rewards":len(experience),
            "positive_rewards":sum(x[2] for x in experience),"replay_buffer_size":len(eligible),"replay_sample_size":len(sample),"replay_positive_count":len(positives),"rejected_statements":rejected,"tests":tests,
            "old_solved":b,"new_solved":n,"completed_pairs":len(tests),"planned_pairs":len(BENCH),
            "promoted":promoted,"weights_changed":selected!=w,
            "portfolio_parameters":len(STRATEGIES)*DIM,"strategies":len(STRATEGIES),
            "limitations":"Small fixed regression gate; not a blind benchmark or ChatGPT comparison. Matched three attempts, variable actual CPU cost. No claim of solving open problems."}
    ck.write_text(json.dumps({"round":prev["round"]+1,"weights":selected,"solved":prev["solved"],"strategies":STRATEGIES},indent=2)+"\n")
    (state/"latest-report.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))
if __name__=="__main__": main()
