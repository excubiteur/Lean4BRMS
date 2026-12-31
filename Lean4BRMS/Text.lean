import Lean4BRMS.Units

/-! Exact decimals in and out. -/
namespace Lean4BRMS

/-- An unsigned decimal such as `187.5` or `0.002`, read exactly. -/
def ParseDecimal (Text : String) : Except String Rat :=
  let Bad := Except.error s!"bad number '{Text}'"
  match Text.splitOn "." with
  | [Whole] => match Whole.toNat? with
    | some Number => .ok Number
    | none => Bad
  | [Whole, Fraction] => match Whole.toNat?, Fraction.toNat? with
    | some _, some _ =>
      .ok (((Whole ++ Fraction).toNat?.getD 0 : Rat) / (10 ^ Fraction.length : Nat))
    | _, _ => Bad
  | _ => Bad

/-- Decimal rendering for reading; all arithmetic stays exact. -/
def FormatDecimal (Value : Rat) (Places : Nat := 4) : String :=
  let Scale := 10 ^ Places
  let Rounded := (Value.num.natAbs * Scale * 2 + Value.den) / (2 * Value.den)
  let Digits := toString (Rounded % Scale)
  let Padded := "".pushn '0' (Places - Digits.length) ++ Digits
  (if Value.num < 0 && Rounded != 0 then "-" else "") ++ s!"{Rounded / Scale}.{Padded}"

def FormatPercentage (Share : Quantity Dimensionless) : String :=
  FormatDecimal (100 * Share.Value) ++ " %"

/-- The unit printed is read off the type, so it cannot disagree with the value. -/
def FormatQuantity {Of : Dimension} (Amount : Quantity Of) (Places : Nat := 4) : String :=
  s!"{FormatDecimal Amount.Value Places} {Of.Symbol}"

end Lean4BRMS
