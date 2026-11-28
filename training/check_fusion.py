"""CPU-only numerical checks of the packed fusion, using real checkpoints."""
import json
import math
from pathlib import Path
from verified_cycle import ACTIONS, forward, order, expert_orders, fuse_models

ROOT = Path(__file__).resolve().parents[1]

def main():
    models = [json.loads((ROOT/"state"/n/"checkpoint.json").read_text())["model"]
              for n in ("verified","joint")]
    model = fuse_models(*models)
    statements = [
        "∀ (n : ℕ), n + 1 > n",
        "∀ (x : ℝ), x^2 ≥ 0",
        "∀ (P Q : Prop), P ∧ Q → Q ∧ P",
        "∀ n : ℕ, 1 < n → (n.Prime ↔ Int.ModEq (n : ℤ) (∑ k ∈ Finset.range n, (Polynomial.Chebyshev.C ℤ ((n : ℤ) - 1)).eval (k : ℤ)) (-1))",
    ]
    assert len(model["w"]) == sum(len(m["w"]) for m in models)
    for s in statements:
        preds = [forward(m,s)[2] for m in models]
        combined = forward(model,s)[2]
        for a,b,c in zip(*preds,combined):
            # The fused odds are the geometric mean of the expert odds.
            odds = math.sqrt(a/(1-a)*b/(1-b))
            assert math.isclose(c,odds/(1+odds),rel_tol=1e-10,abs_tol=1e-10)
        ranks = [order(m,s) for m in models]
        assert expert_orders(model,s) == ranks
        model["fusion"]["mode"] = "balanced"
        fused = order(model,s)
        assert sorted(fused) == list(range(len(ACTIONS)))
        assert set(ranks[0][:3]+ranks[1][:3]) <= set(fused[:6])
        model["fusion"]["mode"] = "consensus"
        assert sorted(order(model,s)) == list(range(len(ACTIONS)))
        print(json.dumps({"statement":s,"verified":[ACTIONS[i] for i in ranks[0]],
                          "joint":[ACTIONS[i] for i in ranks[1]],
                          "balanced":[ACTIONS[i] for i in fused],
                          "consensus":[ACTIONS[i] for i in order(model,s)]},ensure_ascii=False))
    print("Fusion numerical checks passed; not a Lean proof-strength benchmark.")

if __name__ == "__main__":
    main()
