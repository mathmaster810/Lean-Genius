"""Bounded CPU experiment on Mathlib declarations, not a Lean proof verifier."""
import argparse, hashlib, json, re
from collections import Counter
from pathlib import Path
import joblib
from sklearn.feature_extraction import FeatureHasher
from sklearn.neural_network import MLPClassifier
from sklearn.metrics import log_loss
import numpy as np

GROUPS = [
    "simp simpa simp_rw dsimp",
    "rw rwa nth_rw rewrite",
    "exact apply refine exacts",
    "intro intros rintro constructor ext cases rcases induction by_cases obtain",
    "rfl",
    "omega linarith nlinarith ring ring_nf norm_num positivity aesop tauto gcongr grind decide",
]
LABEL = {t:i for i, group in enumerate(GROUPS) for t in group.split()}
DECL = re.compile(r"^[ \t]*(?:@\[[^\n]*?\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+([^\s:(]+)", re.M)
BOUNDARY = re.compile(r"\n\s*(?:def|instance|end|section|variable|namespace|alias|attribute|theorem|lemma)\b")
TOKENS = re.compile(r"[\w'.]+|[^\w\s]", re.UNICODE)
def strip_comments(text):
    # Approximation: does not handle all Lean strings or syntax quotations.
    return re.sub(r"--[^\n]*", "", re.sub(r"/-[\s\S]*?-/", "", text))
def extract(file):
    s = strip_comments(file.read_text(encoding="utf-8"))
    matches = list(DECL.finditer(s))
    for i, m in enumerate(matches):
        part = s[m.end():matches[i+1].start() if i+1<len(matches) else len(s)]
        sep = part.find(":=")
        if not 0 <= sep <= 1200: continue
        statement = part[:sep]
        if BOUNDARY.search(statement): continue
        tactic = re.match(r"\s*by\s+([A-Za-z_][A-Za-z_0-9]*)", part[sep+2:])
        if tactic and tactic[1] in LABEL:
            yield m[1], " ".join(statement.split()), LABEL[tactic[1]]
def features(s):
    t = TOKENS.findall(s)
    return ["u:"+x for x in t] + ["b:"+a+" "+b for a,b in zip(t,t[1:])]
def bucket(s):
    return int(hashlib.sha256(s.encode()).hexdigest()[:8],16)%10
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("mathlib", type=Path)
    ap.add_argument("--output", type=Path, default=Path("training-output"))
    ap.add_argument("--cap", type=int, default=50000)
    args=ap.parse_args()
    if not 1 <= args.cap <= 50000: ap.error("cap must be 1..50000")
    args.output.mkdir(parents=True, exist_ok=True)
    rows=[]; counts=Counter(); seen=set()
    for p in sorted((args.mathlib/"Mathlib").rglob("*.lean")):
        path=p.relative_to(args.mathlib).as_posix()
        split="test" if bucket(path)==0 else "train"
        for name,stmt,label in extract(p):
            key=hashlib.sha256(stmt.encode()).hexdigest()
            if key in seen: continue
            seen.add(key); rows.append((path,name,stmt,label,split,key))
            counts[path]+=1
    # Deterministic capped sample, not an alphabetical-prefix sample.
    rows=sorted(rows,key=lambda r:hashlib.sha256((r[0]+r[1]+r[5]).encode()).hexdigest())[:args.cap]
    tr=[r for r in rows if r[4]=="train"]; te=[r for r in rows if r[4]=="test"]
    if len(tr)<100 or len(te)<20: raise RuntimeError("Insufficient corpus")
    h=FeatureHasher(n_features=2048,input_type="string",alternate_sign=False)
    x=h.transform(features(r[2]) for r in tr); y=np.array([r[3] for r in tr])
    z=h.transform(features(r[2]) for r in te); w=np.array([r[3] for r in te])
    net=MLPClassifier(hidden_layer_sizes=(64,32),batch_size=256,random_state=42,learning_rate_init=.001,max_iter=1)
    classes=np.arange(len(GROUPS))
    def score():
        p=net.predict_proba(z); order=np.argsort(-p,axis=1)
        return {"top1":int((order[:,0]==w).sum()),"top3":int((order[:,:3]==w[:,None]).any(axis=1).sum()),"loss":float(log_loss(w,p,labels=classes))}
    # First partial_fit initializes and performs one epoch; compare epoch 1 to 12.
    net.partial_fit(x,y,classes=classes); before=score()
    weights=[v.copy() for v in net.coefs_+net.intercepts_]
    for _ in range(11): net.partial_fit(x,y)
    after=score()
    freq=Counter(y.tolist()); majority=freq.most_common(1)[0][0]
    report={"task":"first tactic family prediction only","extracted_unique_statements":len(seen),"sampled":len(rows),"train":len(tr),"test":len(te),"files_with_records":len(counts),"parameters":sum(v.size for v in net.coefs_+net.intercepts_),"epochs":12,"epoch1":before,"epoch12":after,"majority_top1":int((w==majority).sum()),"changed_tensors":sum(not np.array_equal(a,b) for a,b in zip(weights,net.coefs_+net.intercepts_)),"lean_verified":0,"limitations":"Heuristic extraction; file-level split and exact-text deduplication do not guarantee semantic or dependency disjointness; not proof success."}
    (args.output/"report.json").write_text(json.dumps(report,indent=2),encoding="utf-8")
    joblib.dump({"hasher":h,"model":net,"groups":GROUPS},args.output/"experimental-model.joblib")
    with (args.output/"manifest.jsonl").open("w",encoding="utf-8") as f:
        for path,name,stmt,label,split,key in rows:
            f.write(json.dumps({"path":path,"name":name,"statement_sha256":key,"label":label,"split":split},ensure_ascii=False)+"\n")
    print(json.dumps(report,indent=2))
if __name__=="__main__": main()
