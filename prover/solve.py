"""Single trusted Lean proposition -> bounded search -> independent certificate.
No problem collection, external AI calls or publication. Run --help for usage.
"""
import argparse
import hashlib
import json
import re
import subprocess
import tempfile
import time
from pathlib import Path

import experiment as exp
from problem_pool import FORBIDDEN
from verified_cycle import classify, fuse_models, order, ACTIONS

ROOT = Path(__file__).resolve().parents[1]

def statement(raw):
    s = " ".join(raw.split())
    if not s or len(s) > 1200 or FORBIDDEN.search(raw) or ":=" in raw:
        raise ValueError("Expected one trusted Lean proposition, not a declaration or proof")
    stack = []
    pairs = {")":"(", "]":"[", "}":"{"}
    for c in s:
        if c in "([{":
            stack.append(c)
        elif c in pairs:
            if not stack or stack.pop() != pairs[c]:
                raise ValueError("Unbalanced delimiters")
    if stack:
        raise ValueError("Unbalanced delimiters")
    return s

def atomic_json(path, value):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(value, ensure_ascii=False, indent=2)+"\n", encoding="utf-8")
    tmp.replace(path)

def make_runner(deadline, attempts, cap):
    def run(project, out, tag, src):
        start = time.monotonic()
        remaining = deadline - start
        status, log, returncode, audit = "budget_exhausted", "", None, None
        if remaining > 0:
            # Each attempt gets a fresh Lean file; concurrent sessions do not collide.
            with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8",
                    suffix=".lean", prefix="GeniusAttempt", dir=project, delete=False) as f:
                f.write(src)
                path = Path(f.name)
            try:
                p = subprocess.run(["lake", "env", "lean", path.name], cwd=project,
                    capture_output=True, text=True, timeout=min(cap, remaining))
                log = p.stdout + "\n" + p.stderr
                returncode = p.returncode
                audit = classify(log, "GeniusTarget")
                if returncode == 0 and audit is True and "sorry" not in log:
                    status = "verified"
                else:
                    status = "rejected"
            except subprocess.TimeoutExpired:
                status = "timeout"
            except OSError as e:
                status, log = "infrastructure_error", str(e)
            finally:
                path.unlink(missing_ok=True)
        result = {"verified":status=="verified", "status":status,
                  "seconds":round(time.monotonic()-start,3), "returncode":returncode, "audit":audit}
        (out/(tag+".lean")).write_text(src, encoding="utf-8")
        (out/(tag+".log")).write_text(log, encoding="utf-8")
        attempts.append({"tag":tag, **result})
        return result, log
    return run

def solve(project, out, s, seconds, cap):
    project, out = project.resolve(), out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    attempts = []
    report = {"statement":s, "sha256":hashlib.sha256(s.encode()).hexdigest(),
              "status":"not_verified", "attempts":attempts, "proof_file":None}
    original_run = exp.run
    exp.run = make_runner(time.monotonic()+seconds, attempts, cap)
    def check(tag, src):
        r, _ = exp.run(project, out, tag, src)
        return r["verified"]
    try:
        # All checks run in separate Lean processes. Never accept a failed health check.
        health = [
            ("true", exp.source("True", ["exact True.intro"]), True),
            ("false", exp.source("False", ["exact True.intro"]), False),
            ("sorry", exp.source("False", ["sorry"]), False),
            ("axiom", exp.source("False", ["exact GeniusForbidden"]).replace(
                "theorem GeniusTarget", "axiom GeniusForbidden : False\ntheorem GeniusTarget"), False)]
        for name, src, expected in health:
            actual = check("health_"+name, src)
            row = attempts[-1]
            if (actual != expected or row["status"] not in ("verified","rejected")
                    or (name in ("sorry","axiom") and (row["returncode"] != 0 or row["audit"] is not False))
                    or (name == "false" and row["returncode"] == 0)):
                report["status"] = "health_check_failed"
                return report
        # A sorry probe is used solely to elaborate the exact target, never as a certificate.
        check("statement_preflight", exp.source(s, ["sorry"]))
        probe = attempts[-1]
        if probe["returncode"] != 0 or probe["audit"] is not False:
            report["status"] = ("statement_not_typechecked" if probe["status"] == "rejected"
                                else probe["status"])
            return report
        engine = (ROOT/"prover/Search.lean").read_text(encoding="utf-8")
        if "search ranked 5 96" not in engine:
            raise RuntimeError("Search engine interface changed")
        # Rebuild the unified model from the latest two expert checkpoints.
        expert_models = {}
        expert_hashes = {}
        for name in ("verified","joint"):
            raw = (ROOT/"state"/name/"checkpoint.json").read_bytes()
            expert_models[name] = json.loads(raw)["model"]
            expert_hashes[name] = hashlib.sha256(raw).hexdigest()
        learned = ROOT/"state/lefttosolve/checkpoint.json"
        if learned.is_file():
            ck=json.loads(learned.read_text(encoding="utf-8"))
            if (ck.get("base_sha256")==expert_hashes["joint"] and
                ck.get("report",{}).get("complete") and
                ck.get("report",{}).get("promoted") and
                ck.get("regression",{}).get("passed") is True):
                expert_models["joint"]=ck["model"]
                report["lefttosolve_revision"]=ck["source"]
        model = fuse_models(expert_models["verified"], expert_models["joint"])
        report["fusion"] = {"hidden_units":len(model["w"]), "experts":expert_hashes,
                            "balanced_order":[ACTIONS[i] for i in order(model,s)]}
        plans = [("balanced",5,96), ("consensus",5,96), ("balanced",7,256),
                 ("consensus",9,512)]
        policy = {}
        policyfile = ROOT/"state/search/policy.json"
        if policyfile.is_file():
            policy = json.loads(policyfile.read_text(encoding="utf-8"))
        for i,(mode,depth,nodes) in enumerate(plans):
            model["fusion"]["mode"] = mode
            tag = f"search_{i}_fusion_{mode}"
            e = exp.enhanced(s, model, policy,
                 engine.replace("search ranked 5 96", f"search ranked {depth} {nodes}"),
                 project, out, tag)
            if e.get("accepted"):
                src = (out/e["proof_file"]).read_text(encoding="utf-8")
                # Final certificate is replayed independently once more.
                if check("final_replay", src):
                    (out/"proof.lean").write_text(src, encoding="utf-8")
                    report.update(status="verified", proof_file="proof.lean",
                                  model="fusion", fusion_mode=mode, trace=e.get("trace", []))
                    break
            if attempts[-1]["status"] in ("budget_exhausted", "infrastructure_error"):
                report["status"] = attempts[-1]["status"]
                break
        if report["status"] == "not_verified" and any(a["status"]=="timeout" for a in attempts):
            report["status"] = "not_verified_with_timeout"
        return report
    except (OSError, ValueError, RuntimeError, KeyError) as e:
        report.update(status="infrastructure_error", error=str(e))
        return report
    finally:
        exp.run = original_run
        atomic_json(out/"report.json", report)

def selftest():
    assert statement("∀ (n : ℕ), n = n") == "∀ (n : ℕ), n = n"
    for invalid in ("", "True := by trivial", "True\naxiom x : False", "(True", "False --x"):
        try:
            statement(invalid)
        except ValueError:
            continue
        raise AssertionError(invalid)
    assert classify("'GeniusTarget' does not depend on any axioms","GeniusTarget") is True
    assert classify("'GeniusTarget' depends on axioms: [sorryAx]","GeniusTarget") is False
    assert classify("'GeniusTarget' depends on axioms: [GeniusForbidden]","GeniusTarget") is False
    assert classify("no audit","GeniusTarget") is None
    print("10 input/audit assertions passed (not Lean verification)")

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("statement_file", nargs="?", type=Path)
    p.add_argument("--project", type=Path)
    p.add_argument("--output", type=Path)
    p.add_argument("--seconds", type=int, default=600)
    p.add_argument("--attempt-seconds", type=int, default=90)
    p.add_argument("--selftest", action="store_true")
    args = p.parse_args()
    if args.selftest:
        selftest()
        return
    if not (args.statement_file and args.project and args.output):
        p.error("statement_file, --project and --output required")
    if not 10 <= args.seconds <= 7200 or not 1 <= args.attempt_seconds <= 600:
        p.error("invalid bounded time limits")
    s = statement(args.statement_file.read_text(encoding="utf-8"))
    report = solve(args.project, args.output, s, args.seconds, args.attempt_seconds)
    print(json.dumps(report,ensure_ascii=False,indent=2))
    raise SystemExit(0 if report["status"]=="verified" else 2)

if __name__ == "__main__":
    main()
