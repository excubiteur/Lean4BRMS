import Lean
import Lean4BRMS.Units

/-! Cancelling units that depend on a set member. `(SGD / uom[s]) * uom[s]`
cannot be evaluated, because `uom[s]` is unknown; `canon%` cancels it
symbolically. Units without members are left alone. -/
namespace Lean4BRMS
open Lean Elab Term Meta

private partial def Factors (Unit : Expr) (Power : Int) (Found : Array (Expr × Int)) :
    Array (Expr × Int) :=
  match Unit.consumeMData.getAppFnArgs with
  | (``Dimension.Multiply, #[L, R]) => Factors R Power (Factors L Power Found)
  | (``Dimension.Divide, #[L, R]) => Factors R (-Power) (Factors L Power Found)
  | (``Dimensionless, #[]) => Found
  | (``Lean4BRMS.Energy, #[]) =>
    Factors (mkConst ``Lean4BRMS.Time) Power (Factors (mkConst ``Lean4BRMS.Power) Power Found)
  | _ => match Found.findIdx? (·.1 == Unit) with
    | some Index => Found.modify Index fun (Atom, Total) => (Atom, Total + Power)
    | none => Found.push (Unit, Power)

private def Canonical (Unit : Expr) : MetaM Expr := do
  let Sorted := (Factors Unit 1 #[]).qsort fun L R => toString L.1 < toString R.1
  let mut Result : Expr := mkConst ``Dimensionless
  let mut Empty := true
  for (Atom, Total) in Sorted do
    for _ in [0:Total.natAbs] do
      Result ← if Total < 0 then mkAppM ``Dimension.Divide #[Result, Atom]
        else if Empty then pure Atom
        else mkAppM ``Dimension.Multiply #[Result, Atom]
      Empty := false
  return Result

private def HasMember (Unit : Expr) : Bool :=
  !Unit.hasExprMVar && (Unit.find? (·.isConstOf ``Dimension.Member)).isSome

syntax (name := CanonicalUnit) "canon% " term:max : term

@[term_elab CanonicalUnit] def ElaborateCanonical : TermElab := fun Source Expected => do
  let Amount ← elabTerm (Source.getArg 1) none
  synthesizeSyntheticMVars
  let Type_ ← instantiateMVars (← inferType Amount)
  let Amount ← match Type_.consumeMData.getAppFnArgs with
    | (``Quantity, #[Unit]) =>
      if HasMember Unit then
        let Canon ← Canonical Unit
        -- finding the normal form is the elaborator's job; the kernel checks it
        let Same ← elabTermEnsuringType (← `(by
          apply Dimension.ext <;>
            simp only [Dimension.Multiply, Dimension.Divide, Lean4BRMS.Dimensionless,
              Lean4BRMS.Power, Lean4BRMS.Time, Lean4BRMS.Energy, Lean4BRMS.SingaporeMoney,
              Lean4BRMS.UnitedStatesMoney, Lean4BRMS.AustralianMoney] <;>
            omega)) (some (← mkEq Unit Canon))
        synthesizeSyntheticMVars
        mkAppM ``Quantity.Recast #[Canon, Amount, ← instantiateMVars Same]
      else pure Amount
    | _ => pure Amount
  ensureHasType Expected Amount

syntax (name := CanonicalDimension) "canonUnit% " term:max : term

@[term_elab CanonicalDimension] def ElaborateDimension : TermElab := fun Source _ => do
  let Unit ← instantiateMVars (← elabTerm (Source.getArg 1) (some (mkConst ``Dimension)))
  if HasMember Unit then Canonical Unit else return Unit

end Lean4BRMS
