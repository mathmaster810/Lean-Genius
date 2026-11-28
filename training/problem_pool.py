"""Conservative, provenance-aware import of a pinned, licensed Lean problem corpus."""
import hashlib
import json
import re
import subprocess
from pathlib import Path

SOURCE = "https://github.com/yangky11/miniF2F-lean4"
REV = "5746b7d6c47855ce1294bed87329618ff7f1bc31"
FORBIDDEN = re.compile(r'\b(?:by|sorry|admit|axiom|unsafe|import|set_option|theorem|lemma|def|macro|elab|run_tac|answer|let)\b|[#\x60";]|/-|--')
HEAD = re.compile(r"(?m)^theorem\s+([A-Za-z_][A-Za-z0-9_]*)\s*([\s\S]*?)\s*:=\s*by\b")

def extract(text):
    text = re.sub(r"/-[\s\S]*?-/", "", text)
    text = re.sub(r"--[^\n]*", "", text)
    matches = list(HEAD.finditer(text))
    if len(matches) != 1:
        return None
    name, head = matches[0].groups()
    if len(head)>1200 or FORBIDDEN.search(head):
        return None
    stack = []
    pairs = {")":"(", "]":"[", "}":"{"}
    for i,c in enumerate(head):
        if c in "([{":
            stack.append(c)
        elif c in pairs:
            if not stack or stack.pop()!=pairs[c]:
                return None
        elif c==":" and not stack:
            binders, prop = head[:i].strip(), head[i+1:].strip()
            if binders and binders[0] not in "({":
                return None
            if not prop:
                return None
            stmt = " ".join((("∀ "+binders+", ") if binders else "").split()+prop.split())
            if not stmt or FORBIDDEN.search(stmt):
                return None
            return name,stmt
    return None

def digest(s):
    return hashlib.sha256(s.encode()).hexdigest()

def load_pool(root):
    root=Path(root)
    if not (root/".git").exists():
        raise ValueError("Pinned problem source is unavailable")
    actual=subprocess.check_output(["git","-C",str(root),"rev-parse","HEAD"],text=True).strip()
    if actual!=REV:
        raise ValueError("Unexpected problem corpus revision")
    rows=[]; seen=set(); scanned=0
    # Deliberately never read MiniF2F/Test or any reference proof.
    for p in sorted((root/"MiniF2F"/"Valid").glob("*.lean")):
        if p.is_symlink() or p.stat().st_size>150000:
            continue
        scanned+=1
        row=extract(p.read_text(encoding="utf-8"))
        if not row:
            continue
        name,stmt=row
        h=digest(stmt)
        if h in seen:
            continue
        seen.add(h)
        family=name.split("_")[0]
        # A heuristic only, not a measured contest difficulty.
        base=0 if name.startswith("mathd_") else 1 if name.startswith(("amc","aime")) else 2
        difficulty=min(4,base+int(len(stmt)>150)+int(len(stmt)>300))
        rows.append({"id":name,"statement":stmt,"sha256":h,"difficulty":difficulty,
                     "family":family,"path":p.relative_to(root).as_posix()})
    return rows,scanned

def select(rows, history, target, round_id, cap=12):
    # Prefer unseen items near the target; revisit failures after a cooldown.
    def key(r):
        h=history.get(r["sha256"],{})
        return (bool(h),abs(r["difficulty"]-target),h.get("tries",0),
                digest(str(round_id)+r["sha256"]))
    choices=[r for r in rows if not history.get(r["sha256"],{}).get("solved")
             and round_id-history.get(r["sha256"],{}).get("last_round",-100)>=2]
    return sorted(choices,key=key)[:cap]

def run_external(root,state,output,round_id,model,candidate,rng,run_batch,collect,order,update,ACTIONS):
    historyfile=state/"pool.json"
    saved=json.loads(historyfile.read_text()) if historyfile.exists() else {"target":0,"items":{}}
    hist=saved["items"]
    report={"source":SOURCE,"revision":REV,"split":"Valid only; official Test untouched",
            "status":"unavailable","target_difficulty":saved["target"],"scanned_files":0,
            "eligible":0,"typechecked":0,"selected":0,"attempts":0,"verified_successes":0,"solved":0}
    if root is None or not Path(root).is_dir():
        return report
    rows,scanned=load_pool(root)
    report.update(status="no_eligible_problem",scanned_files=scanned,eligible=len(rows))
    selected=select(rows,hist,saved["target"],round_id)
    if selected:
        # Sorry here is ONLY a type-check probe, and NEVER a positive training reward.
        probes=run_batch([(r["statement"],"sorry") for r in selected],"external_typecheck",True)
        for row,ok in zip(selected,probes):
            if not ok:
                hist[row["sha256"]]={"id":row["id"],"last_round":round_id,"tries":0,"incompatible":True}
        eligible=[r for r,ok in zip(selected,probes) if ok]
        report["typechecked"]=len(eligible)
        eligible=eligible[:4]
        if eligible:
            ss=[r["statement"] for r in eligible]
            actions=[]
            for s in ss:
                ranks=order(model,s)
                actions.append(ranks[:2]+rng.sample(ranks[2:],2))
            rewards=collect(ss,actions)
            for _ in range(10):
                keys=list(rewards); rng.shuffle(keys)
                for i,a in keys:
                    update(candidate,ss[i],a,rewards[i,a])
            solved=0
            for i,r in enumerate(eligible):
                old=hist.get(r["sha256"],{})
                results={ACTIONS[a]:v for (j,a),v in rewards.items() if i==j}
                won=any(results.values()); solved+=int(won)
                hist[r["sha256"]]={"id":r["id"],"path":r["path"],"difficulty":r["difficulty"],
                    "last_round":round_id,"tries":old.get("tries",0)+1,
                    "solved":won,"tactic_rewards":results}
            report.update(status="verified_attempts",selected=len(ss),attempts=len(rewards),
                          verified_successes=sum(rewards.values()),solved=solved)
            if len(ss)>=3:
                rate=solved/len(ss)
                saved["target"]=max(0,min(4,saved["target"]+(1 if rate>=.75 else -1 if rate<.25 else 0)))
    saved["source"]=SOURCE; saved["revision"]=REV
    historyfile.write_text(json.dumps(saved,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    report["next_target_difficulty"]=saved["target"]
    report["cumulative_solved"]=sum(bool(h.get("solved")) for h in hist.values())
    report["limitations"]="Heuristic parsing, version compatibility checked per selected statement; no natural-language formalization or official benchmark score."
    return report

def selftest():
    assert extract("theorem t (x : ℕ) : x=x := by sorry")==("t","∀ (x : ℕ), x=x")
    assert extract("theorem t : True := by trivial")==("t","True")
    assert extract("theorem t : answer(2)=2 := by sorry") is None
    assert extract("theorem t : True := by sorry\ntheorem u : True := by sorry") is None
    assert extract("theorem t : (by trivial) := by sorry") is None
    r={"sha256":"a","difficulty":0}
    assert select([r],{"a":{"solved":True}},0,3)==[]
    assert select([r],{},0,3)==[r]
    print("7 importer tests passed")

if __name__=="__main__":
    selftest()
