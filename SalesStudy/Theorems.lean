import SalesStudy.Rules

/-! Converting each invoice total gives the same revenue as converting every
line, before any rounding. -/
namespace SalesStudy
open Lean4BRMS Lean4BRMS.Quantity

private def Sum (List : List String) (Term : String → Rat) : Rat :=
  List.foldr (fun Head Rest => Term Head + Rest) 0

private theorem SumOfTotal {Of : Dimension} (L : List String) (F : String → Quantity Of) :
    (Total (L.map F)).Value = Sum L fun X => (F X).Value := by
  induction L with
  | nil => rfl
  | cons H T Step => simp [Sum, Step]

private theorem SumScale (L : List String) (C : Rat) (F : String → Rat) :
    C * Sum L F = Sum L fun X => C * F X := by
  induction L with
  | nil => simp [Sum, Rat.mul_zero]
  | cons H T Step =>
    show C * (F H + Sum T F) = C * F H + Sum T fun X => C * F X
    rw [Rat.mul_add, Step]

theorem RevenueIsSumOfConvertedLines (D : Sales.Data) :
    (Sales.Revenue D).Value =
      Sum D.Countries fun k => Sum D.Products fun s =>
        (D.ExchangeRate k).Value * ((D.ListPrice k s).Value * (D.Ordered k s).Value) := by
  show (Total (D.Countries.map fun k => _)).Value = _
  rw [SumOfTotal]
  congr 1
  funext k
  show (D.ExchangeRate k).Value *
    (Total (D.Products.map fun s => Sales.LineValue D k s)).Value = _
  rw [SumOfTotal, SumScale]
  rfl

end SalesStudy
