"""Fine-tune the existing ten-action network on two pinned Lean proof corpora."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import numpy as np
from verified_cycle import ACTIONS, features

SOURCES = {
    'rh': ('38dc5337b9244e83d252781133df8c4871f7d0f4', 'src'),
    'ns': ('f9e8bc5b38b6e212696e8a30e3e91517af887bbd', 'NavierStokes'),
}
DECL = re.compile(r"^(?:@\[[^\n]*?\]\s*)?(?:(?:private|protected|public|noncomputable) +)*(?:lemma|theorem) +[^\s:(]+(.*)")
LABEL = re.compile(r'^\s*(?:by\s+)?(' + '|'.join(ACTIONS) + r')(?![\w?!\'])')
COMMENTS = re.compile(r'/-|-/|--[^\n]*')

def uncomment(source):
    depth = start = 0
    parts = []
    # Lean block comments nest. A line-comment marker inside a block must not
    # consume its closing delimiter, so use a separate scanner inside blocks.
    delimiters = re.compile(r'/-|-/')
    while True:
        match = (delimiters if depth else COMMENTS).search(source, start)
        if not match:
            if not depth:
                parts.append(source[start:])
            break
        part = source[start:match.start()]
        parts.append('\n' * part.count('\n') if depth else part)
        token = match.group()
        if token == '/-':
            depth += 1
        elif token == '-/' and depth:
            depth -= 1
        parts.append(' ')
        start = match.end()
    return ''.join(parts)

def digest(s):
    return hashlib.sha256(s.encode()).hexdigest()

def extract(path):
    lines = uncomment(path.read_text()).splitlines()
    for i, line in enumerate(lines):
        match = DECL.match(line)
        if not match:
            continue
        chunks = [match[1]]
        j = i
        while ':=' not in chunks[-1] and j+1 < min(i+30, len(lines)):
            j += 1
            if lines[j] and not lines[j][0].isspace():
                break
            chunks.append(lines[j])
        head, sep, body = ' '.join(chunks).partition(':=')
        if not sep:
            continue
        if not body.strip() or body.strip() == 'by':
            if j+1 >= len(lines) or not lines[j+1].startswith(' '):
                continue
            body += ' ' + lines[j+1].strip()
        label = LABEL.match(body)
        if label:
            yield ' '.join(head.split()), ACTIONS.index(label[1])

def collect(root, key, excluded):
    revision, directory = SOURCES[key]
    if subprocess.check_output(['git','-C',str(root),'rev-parse','HEAD'], text=True).strip() != revision:
        raise ValueError('Source revision mismatch: '+key)
    rows = []
    for path in sorted((root/directory).rglob('*.lean')):
        rel = path.relative_to(root).as_posix()
        if rel in excluded:
            continue
        split = 'test' if int(digest(key+rel)[:8],16)%5 == 0 else 'train'
        for statement, label in extract(path):
            rows.append((split, statement, label))
    return rows

def main():
    parser = argparse.ArgumentParser()
    for arg in ('rh','ns','base','out','probes'):
        parser.add_argument('--'+arg, type=Path, required=True)
    a = parser.parse_args()
    probes = json.loads(a.probes.read_text())
    data = {k:collect(getattr(a,k),k,{p['file'] for p in probes if p['domain']==k}) for k in SOURCES}
    held = {s for rows in data.values() for split,s,_ in rows if split=='test'}
    dataset = {}
    seen = set()
    for k,rows in data.items():
        for split,s,label in rows:
            if (split=='train' and s in held) or s in seen:
                continue
            seen.add(s)
            dataset.setdefault((k,split),[]).append((s,label))
    rng = np.random.default_rng(49203)
    train = []
    count = min(len(dataset[k,'train']) for k in SOURCES)
    for k in SOURCES:
        rows = dataset[k,'train']
        train.extend(rows[i] for i in rng.choice(len(rows),count,replace=False))
    initial = json.loads(a.base.read_text())['model']
    w,v = (np.array(initial[n]) for n in ('w','v'))
    def arrays(rows):
        return np.array([features(s) for s,_ in rows]), np.array([label for _,label in rows])
    def score():
        out = {}
        for k in SOURCES:
            x,y = arrays(dataset[k,'test'])
            hidden = np.tanh(x @ w.T)
            rank = np.argsort(-(hidden @ v[:,:-1].T + v[:,-1]),axis=1)
            out[k] = {'total':len(y),'top1':int((rank[:,0]==y).sum()),
                      'top3':int((rank[:,:3]==y[:,None]).any(axis=1).sum())}
        return out
    frequency = [i for i,_ in Counter(label for _,label in train).most_common()]
    fixed = {k:sum(label == frequency[0] for _,label in dataset[k,'test']) for k in SOURCES}
    before = score()
    x,y = arrays(train)
    for _ in range(45):
        for idx in np.array_split(rng.permutation(len(y)),max(1,len(y)//64)):
            h = np.tanh(x[idx] @ w.T)
            logits = h @ v[:,:-1].T + v[:,-1]
            prob = np.exp(logits-logits.max(axis=1,keepdims=True))
            delta = prob/prob.sum(axis=1,keepdims=True)
            delta[np.arange(len(idx)),y[idx]] -= 1
            delta /= len(idx)
            grad = (delta @ v[:,:-1])*(1-h*h)
            v[:,:-1] -= .12*delta.T @ h
            v[:,-1] -= .12*delta.sum(axis=0)
            w -= .12*grad.T @ x[idx]
    a.out.mkdir(parents=True,exist_ok=True)
    model = {'w':w.tolist(),'v':v.tolist()}
    stats = {'method':'first source tactic imitation, not proof success','source_revisions':SOURCES,
             'base_sha256':hashlib.sha256(a.base.read_bytes()).hexdigest(),'train_per_domain':count,
             'frequency_top1':fixed,'labels':dict(Counter(ACTIONS[i] for _,i in train)),'before':before,'after':score()}
    (a.out/'checkpoint.json').write_text(json.dumps({'model':model,'actions':ACTIONS})+'\n')
    (a.out/'training.json').write_text(json.dumps(stats,indent=2)+'\n')
    print(json.dumps(stats))

if __name__ == '__main__':
    main()
