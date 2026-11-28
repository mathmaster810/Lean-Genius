"""Small, bounded Lean-verified reward-learning experiment. No external AI APIs."""
import argparse
import json
import math
import random
import re
import subprocess
from pathlib import Path
from problem_pool import run_external

ACTIONS = ("rfl", "simp", "omega", "ring", "norm_num", "linarith",
           "nlinarith", "tauto", "aesop", "positivity")
TOKENS = ("ℕ","ℤ","ℝ","∀","→","↔","∧","∨","¬","=","≤","<","+", "*","^","-","%","∣","(", ")", "True", "False")
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
H = 16
VERSION = 1

def sigmoid(x):
    return 1 / (1 + math.exp(-max(-40, min(40, x))))

def features(s):
    return [1.0] + [min(s.count(t), 6)/6 for t in TOKENS] + [min(len(s), 300)/300]

def init():
    r = random.Random(42)
    return {"w":[[r.uniform(-.15,.15) for _ in features("")] for _ in range(H)],
            "v":[[r.uniform(-.15,.15) for _ in range(H+1)] for _ in ACTIONS]}

def forward(model,s):
    x = features(s)
    h = [math.tanh(sum(a*b for a,b in zip(row,x))) for row in model["w"]]
    p = [sigmoid(sum(a*b for a,b in zip(row,h+[1.]))) for row in model["v"]]
    return x,h,p

def fuse_models(verified, joint):
    """Pack both trained hidden layers into one model; preserve both expert heads."""
    width = len(verified["w"])
    other = len(joint["w"])
    if min(width, other) < 1:
        raise ValueError("Empty expert")
    for m, h in ((verified, width), (joint, other)):
        if len(m["v"]) != len(ACTIONS) or any(len(row) != h+1 for row in m["v"]):
            raise ValueError("Incompatible tactic vocabulary or hidden width")
        if any(len(row) != len(features("")) for row in m["w"]):
            raise ValueError("Incompatible feature vocabulary")
        if not all(math.isfinite(x) for row in m["w"]+m["v"] for x in row):
            raise ValueError("Non-finite checkpoint")
    # The packed network's logit is the exact arithmetic mean of expert logits.
    w = [row.copy() for row in verified["w"]+joint["w"]]
    v = [[0.5*x for x in a[:-1]+b[:-1]]+[(a[-1]+b[-1])*0.5]
         for a,b in zip(verified["v"],joint["v"])]
    return {"w":w, "v":v, "fusion":{"split":width,
            "biases":[[row[-1] for row in m["v"]] for m in (verified,joint)]}}

def expert_orders(model, s):
    _,h,_ = forward(model,s)
    split = model["fusion"]["split"]
    biases = model["fusion"]["biases"]
    logits = [[2*sum(a*b for a,b in zip(row[:split],h[:split]))+biases[0][j]
               for j,row in enumerate(model["v"])],
              [2*sum(a*b for a,b in zip(row[split:-1],h[split:]))+biases[1][j]
               for j,row in enumerate(model["v"])]]
    return [sorted(range(len(ACTIONS)),key=lambda j:(-values[j],j)) for values in logits]

def order(model,s):
    p=forward(model,s)[2]
    if "fusion" not in model:
        return sorted(range(len(ACTIONS)),key=lambda j:(-p[j],j))
    experts = expert_orders(model,s)
    positions = [{a:i for i,a in enumerate(r)} for r in experts]
    # Rank-based combination avoids comparing differently calibrated confidence scores.
    consensus = sorted(range(len(ACTIONS)),
        key=lambda j:(-sum(1/(3+r[j]) for r in positions),-p[j],j))
    if model["fusion"].get("mode") == "consensus":
        return consensus
    # Keep both specialists' top three tactics in the first six slots.
    prefix = list(dict.fromkeys(a for pair in zip(*(r[:3] for r in experts)) for a in pair))
    return prefix+[a for a in consensus if a not in prefix]

def update(model,s,a,reward,lr=.04):
    if "fusion" in model:
        raise ValueError("Train the original expert checkpoints, then fuse again")
    x,h,p=forward(model,s)
    delta=p[a]-reward
    prev=model["v"][a][:-1].copy()
    for j,z in enumerate(h+[1.]): model["v"][a][j]-=lr*delta*z
    for j,z in enumerate(h):
        d=delta*prev[j]*(1-z*z)
        for k,u in enumerate(x): model["w"][j][k]-=lr*d*u

def curriculum(seed,count,level,split):
    r=random.Random(seed)
    # Disjoint numeric ranges per split, changing every round.
    offset=1+100*(seed//10)+{"train":0,"validation":30,"test":60}[split]
    out=[]
    aa=r.sample(range(1,26),count); bb=r.sample(range(1,26),count)
    for i in range(count):
        a=offset+aa[i]; b=offset+bb[i]
        n=2+min(level,4)
        family=(i+seed)%12
        if family==0: s=f"∀ x : ℕ, x + {a} ≥ x"
        elif family==1: s=f"∀ x : ℤ, (x + {a}) * (x + {b}) = x*x + ({a}+{b})*x + {a}*{b}"
        elif family==2: s=f"∀ x : ℤ, x ≤ {a} → x + {b} ≤ {a+b}"
        elif family==3: s=f"∀ x : ℝ, (x + {a})^2 ≥ 0"
        elif family==4: s=f"∀ x : ℕ, x * {a} + x * {b} = x * ({a}+{b})"
        elif family==5: s=f"∀ x : ℤ, x - {a} + {a} = x"
        elif family==6: s=f"({a} : ℕ) ^ {n} > 0"
        elif family==7: s=f"∀ x : ℕ, x < {a} → x + {b} < {a+b}"
        elif family==8: s=f"∀ x : ℝ, x ≥ {a} → x + {b} > {a+b-1}"
        elif family==9: s=f"∀ x : ℤ, (x + {b})^2 = x^2 + 2*{b}*x + {b}^2"
        elif family==10: s=f"∀ x : ℕ, x = {a} ∧ x ≤ {a+b} → x = {a}"
        else: s=f"∀ x : ℤ, x = {a} → x + {b} = {a+b}"
        out.append(s)
    return out

def classify(stdout,name):
    pattern=r"['‘]?"+re.escape(name)+r"['’]?\s+"
    if re.search(pattern+r"does not depend on any axioms",stdout): return True
    m=re.search(pattern+r"depends on axioms:\s*\[([^\]]*)\]",stdout)
    if m: return {v.strip().strip("'") for v in m[1].split(",") if v.strip()} <= ALLOW
    return None

def run_batch(project, items, output, tag, health=False, preflight=False):
    lines=["import Mathlib","set_option maxHeartbeats 50000","set_option maxRecDepth 1000"]
    if tag.startswith('external_'):
        lines.append('open BigOperators Real Nat Topology Rat')
    spans=[]
    if health: lines.append("axiom GeniusForbidden : False")
    for i,(s,t) in enumerate(items):
        name=f"Genius_{tag}_{i:04d}"
        start=len(lines)+1
        lines += [f"theorem {name} : {s} := by","  intros",f"  {t}",f"#print axioms {name}"]
        spans.append((name,start,len(lines)))
    source=project/"GeniusRound.lean"
    source.write_text("\n".join(lines)+"\n",encoding="utf-8")
    p=subprocess.run(["lake","env","lean",source.name],cwd=project,
                     capture_output=True,text=True,timeout=420)
    log=p.stdout+"\n"+p.stderr
    (output/f"{tag}.lean").write_text(source.read_text(encoding="utf-8"),encoding="utf-8")
    (output/f"{tag}.log").write_text(log,encoding="utf-8")
    bad=set()
    for line in log.splitlines():
        if "error:" not in line: continue
        m=re.search(r"GeniusRound\.lean:(\d+):\d+:\s*error:",line)
        if not m: raise RuntimeError("Unexpected Lean error: "+line[:300])
        n=int(m[1])
        match=[name for name,lo,hi in spans if lo<=n<=hi]
        if not match: raise RuntimeError("Lean infrastructure error: "+line[:300])
        bad.add(match[0])
    if p.returncode and not bad: raise RuntimeError("Unexpected Lean exit "+str(p.returncode))
    results=[]
    for name,_,_ in spans:
        audited=classify(log,name)
        if audited is None and name not in bad: raise RuntimeError("Missing axiom audit: "+name)
        results.append(bool((audited is False if preflight else audited is True) and name not in bad))
    return results

def collect(project,statements,choices,output,tag):
    keys=[(i,a) for i,acts in enumerate(choices) for a in acts]
    results=run_batch(project,[(statements[i],ACTIONS[a]) for i,a in keys],output,tag)
    return {k:int(v) for k,v in zip(keys,results)}

def scores(model,statements,rewards,baseline=False):
    top1=top3=oracle=0
    for i,s in enumerate(statements):
        ranked=list(range(len(ACTIONS))) if baseline else order(model,s)
        top1+=rewards[i,ranked[0]]
        top3+=max(rewards[i,a] for a in ranked[:3])
        oracle+=max(rewards[i,a] for a in ranked)
    return {"top1":top1,"top3":top3,"oracle":oracle,"total":len(statements)}

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--project",type=Path,required=True)
    ap.add_argument("--state",type=Path,required=True)
    ap.add_argument("--output",type=Path,required=True)
    ap.add_argument("--external-source",type=Path)
    args=ap.parse_args()
    project=args.project.resolve(); state=args.state.resolve(); output=args.output.resolve()
    output.mkdir(parents=True,exist_ok=True); state.mkdir(parents=True,exist_ok=True)
    health=run_batch(project,[("True","exact True.intro"),("False","exact True.intro"),
        ("False","sorry"),("False","exact GeniusForbidden")],output,"health",health=True)
    if health != [True,False,False,False]: raise RuntimeError("Kernel/audit health checks failed: "+str(health))
    ck=state/"checkpoint.json"
    old=json.loads(ck.read_text()) if ck.exists() else {"version":VERSION,"round":0,"level":0,"model":init(),"verified_rewards":0,"accepted_updates":0}
    if old["version"]!=VERSION: raise RuntimeError("Checkpoint version mismatch")
    round_id=old["round"]+1; level=old["level"]; previous=old["model"]
    candidate=json.loads(json.dumps(previous))
    rng=random.Random(round_id)
    train=curriculum(round_id*10,18,level,"train")
    val=curriculum(round_id*10+1,8,level,"validation")
    test=curriculum(round_id*10+2,8,level,"test")
    if len(set(train+val+test))!=len(train+val+test): raise RuntimeError("Duplicate statements across splits")
    choices=[]
    for s in train:
        rank=order(previous,s)
        choices.append(rank[:2]+rng.sample(rank[2:],2))
    tr=collect(project,train,choices,output,"train")
    if not any(tr.values()): raise RuntimeError("No verified positive reward; no checkpoint update")
    for _ in range(15):
        pairs=list(tr); rng.shuffle(pairs)
        for i,a in pairs: update(candidate,train[i],a,tr[i,a])
    external=run_external(args.external_source,state,output,round_id,previous,candidate,rng,
        lambda items,tag,preflight:run_batch(project,items,output,tag,preflight=preflight),
        lambda ss,choices:collect(project,ss,choices,output,'external_train'),order,update,ACTIONS)
    all_choices=lambda ss:[list(range(len(ACTIONS))) for _ in ss]
    va=collect(project,val,all_choices(val),output,"validation")
    te=collect(project,test,all_choices(test),output,"test")
    before=scores(previous,val,va); after=scores(candidate,val,va)
    promoted=(after["top3"],after["top1"]) >= (before["top3"],before["top1"])
    selected=candidate if promoted else previous
    changed=selected!=previous
    accepted=old["accepted_updates"]+int(promoted and changed)
    # Evaluation is a fresh numeric-instance holdout, not an independent problem-family benchmark.
    report={"version":VERSION,"round":round_id,"level":level,"resumed":ck.exists(),
        "health_checks_passed":4,"external_curriculum":external,"train_problems":len(train),"train_attempts":len(tr),
        "verified_train_successes":sum(tr.values()),"train_problems_solved":len({i for (i,a),v in tr.items() if v}),
        "validation_before":before,"validation_candidate":after,"promoted":promoted,"weights_changed":changed,
        "test_previous":scores(previous,test,te),"test_selected":scores(selected,test,te),
        "test_fixed_order":scores(previous,test,te,True),
        "method":"contextual bandit, observed binary Lean reward, one tactic per attempt",
        "limitations":"Generated template families; new numeric instances, not novel theorem families. No multi-step search or general-math benchmark."}
    # The proof certificates and reward observations are retained, not model predictions.
    experiences=[{"round":round_id,"statement":train[i],"tactic":ACTIONS[a],"reward":r}
                 for (i,a),r in sorted(tr.items())]
    with (state/"experience.jsonl").open("a",encoding="utf-8") as f:
        for e in experiences: f.write(json.dumps(e,ensure_ascii=False)+"\n")
    new={"version":VERSION,"round":round_id,"level":min(4,level+int(promoted and after["top3"]>=7)),
         "model":selected,"verified_rewards":old["verified_rewards"]+len(tr)+external["attempts"],
         "accepted_updates":accepted}
    ck.write_text(json.dumps(new,indent=2,allow_nan=False)+"\n",encoding="utf-8")
    (state/"latest-report.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    with (state/"history.jsonl").open("a",encoding="utf-8") as f: f.write(json.dumps(report)+"\n")
    print(json.dumps(report,indent=2))

if __name__=="__main__": main()
