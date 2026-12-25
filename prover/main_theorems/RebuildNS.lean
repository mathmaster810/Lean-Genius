import CertificateChecker

open Lean
namespace LeanGenius

-- Build closed kernel terms from the two *lower* results, with fresh
-- placeholders below turned into locally nameless binders. No lookup of
-- the published target's proof field is needed.
def variableAt (i : Nat) : Expr := .fvar ⟨Name.mkSimple ("v" ++ toString i)⟩

def bind (name : Name) (type var body : Expr) : Expr :=
  .lam name type (body.abstract #[var]) .default

def witnessProof (adapter : Name) (goal nu prop evidence : Expr)
    (args : Array Expr) (fuel : Nat) : Except String Expr := do
  match fuel with
  | 0 =>
    unless prop.isAppOfArity `And 2 do throw "expected candidate and nonexistence"
    return mkAppN (mkConst adapter) (#[nu] ++ args ++ #[.proj `And 0 evidence, .proj `And 1 evidence])
  | fuel+1 =>
    unless prop.isAppOfArity `Exists 2 do throw "expected witness"
    let α := prop.getAppArgs[0]!
    let pred := prop.getAppArgs[1]!
    let .lam name _ body _ := pred | throw "expected a witness predicate"
    let x := variableAt (2 + args.size*2)
    let h := variableAt (3 + args.size*2)
    let next := body.instantiate1 x
    let proof ← witnessProof adapter goal nu next h (args.push x) fuel
    let k := bind name α x (bind `h next h proof)
    return mkAppN (mkConst `Exists.elim prop.getAppFn.constLevels!) #[α,pred,goal,evidence,k]

def rebuild (env : Export.ExportedEnv) (target lower adapter : Name) :
    Except String Export.ExportedEnv := do
  let some (.thmInfo targetInfo) := env.constMap[target]? | throw "missing target"
  let some (.thmInfo lowerInfo) := env.constMap[lower]? | throw "missing construction"
  let some (.defnInfo statement) := env.constMap[lowerInfo.type.constName!]? | throw "missing lower statement"
  let nu := variableAt 0
  let hnu := variableAt 1
  let .forallE _ real targetBody _ := targetInfo.type | throw "expected viscosity"
  let .forallE _ pos goalBody _ := targetBody.instantiate1 nu | throw "expected positivity"
  let .forallE _ _ lowerBody _ := statement.value | throw "expected quantified construction"
  let .forallE _ _ result _ := lowerBody.instantiate1 nu | throw "expected positive viscosity"
  let proof ← witnessProof adapter (goalBody.instantiate1 hnu) nu (result.instantiate1 hnu)
    (mkApp2 (mkConst lower) nu hnu) #[] 4
  let value := bind `nu real nu (bind `hnu pos hnu proof)
  return {env with constMap := env.constMap.insert target (.thmInfo {targetInfo with value})}

end LeanGenius

def main (args : List String) : IO Unit := do
  let [ref, sol] := args | throw <| IO.userError "expected challenge and solution"
  let challenge ← CertificateChecker.parseFile ref
  let source ← CertificateChecker.parseFile sol
  let c := `NavierStokes.Comparator.navier_stokes_breakdown_R3
  let d := `NavierStokes.Comparator.navier_stokes_breakdown_periodic
  let mut fresh := source
  for (target,construction,adapter) in #[
      (c,`NavierStokesR3.theorem_1_1,`NavierStokesR3.comparator_of_breakdown),
      (d,`NavierStokes.PeriodicPaper.periodic_corollary,`NavierStokes.ComparatorBridge.option_D_of_paper_candidate)] do
    fresh ← IO.ofExcept <| LeanGenius.rebuild fresh target construction adapter
  -- Both published target bodies have now been replaced. Remove their public
  -- wrapper lemmas too; replay fails on any remaining reference to them.
  for name in #[`NavierStokes.ComparatorBridge.navier_stokes_breakdown_R3,
                `NavierStokes.ComparatorBridge.navier_stokes_breakdown_periodic] do
    fresh := { fresh with constMap := fresh.constMap.erase name }
  CertificateChecker.auditAllDeclarations fresh
  IO.ofExcept <| Comparator.compareAt challenge fresh (#[c,d] ++ CertificateChecker.permittedAxioms)
    #[] CertificateChecker.primitiveTargets
  IO.ofExcept <| Comparator.checkAxioms fresh #[c,d] #[] CertificateChecker.permittedAxioms
  CertificateChecker.report s!"Replaying {fresh.constMap.size} declarations with new proof terms"
  CertificateChecker.replay fresh
  CertificateChecker.report "VERIFIED rebuilt whole-space and periodic theorems"
