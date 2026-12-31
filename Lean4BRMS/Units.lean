/-! Quantities whose unit is part of their type. Exponents are computed by the
type checker; at run time a quantity is just its `Rat`. -/
namespace Lean4BRMS

structure Dimension where
  MegawattExponent : Int := 0
  HourExponent : Int := 0
  SingaporeDollarExponent : Int := 0
  UnitedStatesDollarExponent : Int := 0
  AustralianDollarExponent : Int := 0
  deriving DecidableEq, Repr

attribute [ext] Dimension

instance : Inhabited Dimension := ⟨{}⟩

namespace Dimension
/-- The unit of one member of a set, such as one product. Opaque: all that is
known about it is that it equals itself. -/
opaque Member (Family Key : String) : Dimension
@[reducible] def Multiply (Left Right : Dimension) : Dimension :=
  ⟨Left.MegawattExponent + Right.MegawattExponent, Left.HourExponent + Right.HourExponent,
   Left.SingaporeDollarExponent + Right.SingaporeDollarExponent,
   Left.UnitedStatesDollarExponent + Right.UnitedStatesDollarExponent,
   Left.AustralianDollarExponent + Right.AustralianDollarExponent⟩
@[reducible] def Divide (Left Right : Dimension) : Dimension :=
  ⟨Left.MegawattExponent - Right.MegawattExponent, Left.HourExponent - Right.HourExponent,
   Left.SingaporeDollarExponent - Right.SingaporeDollarExponent,
   Left.UnitedStatesDollarExponent - Right.UnitedStatesDollarExponent,
   Left.AustralianDollarExponent - Right.AustralianDollarExponent⟩

def Symbol (Of : Dimension) : String :=
  let Factors := [("SGD", Of.SingaporeDollarExponent), ("USD", Of.UnitedStatesDollarExponent),
    ("AUD", Of.AustralianDollarExponent),
    ("MW", Of.MegawattExponent), ("h", Of.HourExponent)]
  let Join (List : List (String × Int)) := "·".intercalate (List.map fun (Name, Power) =>
    if Power.natAbs == 1 then Name else s!"{Name}^{Power.natAbs}")
  let Above := Join (Factors.filter fun Factor => 0 < Factor.2)
  let Below := Join (Factors.filter fun Factor => Factor.2 < 0)
  if Below.isEmpty then Above
  else if Above.isEmpty then s!"1/({Below})" else s!"{Above}/({Below})"
end Dimension

@[reducible] def Dimensionless : Dimension := {}
@[reducible] def Power : Dimension := { MegawattExponent := 1 }
@[reducible] def Time : Dimension := { HourExponent := 1 }
@[reducible] def Energy : Dimension := Power.Multiply Time
@[reducible] def SingaporeMoney : Dimension := { SingaporeDollarExponent := 1 }
@[reducible] def UnitedStatesMoney : Dimension := { UnitedStatesDollarExponent := 1 }

@[reducible] def AustralianMoney : Dimension := { AustralianDollarExponent := 1 }

structure Quantity (Of : Dimension) where
  Value : Rat
  deriving DecidableEq, Inhabited, Repr

namespace Quantity
variable {Of Other : Dimension}
@[ext] theorem Extensionality {Left Right : Quantity Of} (Same : Left.Value = Right.Value) :
    Left = Right := by cases Left; cases Right; cases Same; rfl

instance : Add (Quantity Of) := ⟨fun Left Right => ⟨Left.Value + Right.Value⟩⟩
instance : Sub (Quantity Of) := ⟨fun Left Right => ⟨Left.Value - Right.Value⟩⟩
instance : HMul (Quantity Of) (Quantity Other) (Quantity (Of.Multiply Other)) :=
  ⟨fun Left Right => ⟨Left.Value * Right.Value⟩⟩
instance : HDiv (Quantity Of) (Quantity Other) (Quantity (Of.Divide Other)) :=
  ⟨fun Left Right => ⟨Left.Value / Right.Value⟩⟩
/-- A bare number scales a quantity and keeps its unit. -/
instance : HMul Rat (Quantity Of) (Quantity Of) := ⟨fun Factor Right => ⟨Factor * Right.Value⟩⟩
instance : HMul Nat (Quantity Of) (Quantity Of) := ⟨fun Factor Right => ⟨(Factor : Rat) * Right.Value⟩⟩
instance : LE (Quantity Of) := ⟨fun Left Right => Left.Value ≤ Right.Value⟩
instance : LT (Quantity Of) := ⟨fun Left Right => Left.Value < Right.Value⟩
instance (Left Right : Quantity Of) : Decidable (Left ≤ Right) :=
  inferInstanceAs (Decidable (Left.Value ≤ Right.Value))
instance (Left Right : Quantity Of) : Decidable (Left < Right) :=
  inferInstanceAs (Decidable (Left.Value < Right.Value))
/-- Zero has every unit. -/
instance : OfNat (Quantity Of) 0 := ⟨⟨0⟩⟩
instance : OfNat (Quantity Dimensionless) 1 := ⟨⟨1⟩⟩

@[simp] theorem ValueOfAdd (L R : Quantity Of) : (L + R).Value = L.Value + R.Value := rfl
@[simp] theorem ValueOfSubtract (L R : Quantity Of) : (L - R).Value = L.Value - R.Value := rfl
@[simp] theorem ValueOfMultiply (L : Quantity Of) (R : Quantity Other) :
    (L * R).Value = L.Value * R.Value := rfl
@[simp] theorem ValueOfDivide (L : Quantity Of) (R : Quantity Other) :
    (L / R).Value = L.Value / R.Value := rfl
@[simp] theorem ValueOfZero : (0 : Quantity Of).Value = 0 := rfl
@[simp] theorem ValueOfOne : (1 : Quantity Dimensionless).Value = 1 := rfl
theorem LessIff (L R : Quantity Of) : L < R ↔ L.Value < R.Value := Iff.rfl
theorem LessOrEqualIff (L R : Quantity Of) : L ≤ R ↔ L.Value ≤ R.Value := Iff.rfl
/-- Write a quantity's unit another way. It needs a proof that the two are the
same unit, which the kernel checks. -/
def Recast {Of : Dimension} (To : Dimension) (Amount : Quantity Of) (_Same : Of = To) :
    Quantity To := ⟨Amount.Value⟩

end Quantity

def Megawatt : Quantity Power := ⟨1⟩
def Hour : Quantity Time := ⟨1⟩
def MegawattHour : Quantity Energy := ⟨1⟩
def SingaporeDollar : Quantity SingaporeMoney := ⟨1⟩
def UnitedStatesDollar : Quantity UnitedStatesMoney := ⟨1⟩
def AustralianDollar : Quantity AustralianMoney := ⟨1⟩
abbrev AUD := AustralianDollar
abbrev MW := Megawatt
abbrev MWh := MegawattHour
abbrev SGD := SingaporeDollar
abbrev USD := UnitedStatesDollar

/-- Only quantities of one unit can be added up. -/
def Total {Of : Dimension} (Values : List (Quantity Of)) : Quantity Of := Values.foldr (· + ·) 0

open Quantity

@[simp] theorem TotalOfEmpty {Of : Dimension} : (Total ([] : List (Quantity Of))) = 0 := rfl
@[simp] theorem TotalOfCons {Of : Dimension} (Head : Quantity Of) (Tail) :
    Total (Head :: Tail) = Head + Total Tail := rfl

theorem TotalOfAppend {Of : Dimension} (Left Right : List (Quantity Of)) :
    (Total (Left ++ Right)).Value = (Total Left).Value + (Total Right).Value := by
  induction Left with
  | nil => simp [Rat.zero_add]
  | cons Head Tail Induction => simp [Induction, Rat.add_assoc]

end Lean4BRMS
