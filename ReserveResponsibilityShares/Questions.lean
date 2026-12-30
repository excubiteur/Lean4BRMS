import ReserveResponsibilityShares.Model

/-! Questions to put to an interval. -/
namespace ReserveResponsibilityShares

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

/-- Who pays what? -/
def Report (Interval : MarketInterval) : String :=
  let Header := s!"PRQ {FormatQuantity (PRQ Interval)}  SRQ {FormatQuantity (SRQ Interval)}  \
    TRQ {FormatQuantity (TRQ Interval)}"
  let Rows := (AllShares Interval).map fun (Unit, Share) =>
    let Kind := if Unit.IsSCU then "SCU" else if IsPCU Unit then "PCU" else "-"
    s!"{Unit.Name}\t{Kind}\t{FormatQuantity Unit.SZ}\t{FormatPercentage Share}"
  "\n".intercalate (Header :: Rows)

/-- How much money, and at what effective price per MWh of the unit's size? -/
def Invoice (Interval : MarketInterval) (ReserveCost : Quantity SingaporeMoney) : String :=
  let Rows := (ReserveCharges Interval ReserveCost).map fun (Unit, Charge) =>
    let Rate := if 0 < Unit.SZ then FormatQuantity (Charge / Unit.SZ) 2 else "-"
    s!"{Unit.Name}\t{FormatQuantity Charge 2}\t{Rate}"
  "\n".intercalate (s!"Reserve cost {FormatQuantity ReserveCost 2}" :: Rows)

/-- Why does this unit pay that? -/
def Why (Interval : MarketInterval) (Name : String) : String :=
  match Interval.find? (·.Name == Name) with
  | none => s!"no unit '{Name}'"
  | some Unit =>
    let Share := FormatPercentage (RRS Interval Name)
    if Unit.IsSCU then
      s!"{Name} is an SCU: SZ / TRQ = {FormatQuantity Unit.SZ} / \
        {FormatQuantity (TRQ Interval)} = {Share} (A.8.1)"
    else if !IsPCU Unit then
      s!"{Name}: size {FormatQuantity Unit.SZ} is not above CSZ, so it pays no reserve (A.4.1)"
    else
      let Units := PCUs Interval
      let Position := Units.findIdx (·.Name == Name)
      let Tiers := ReserveTiers (PRQ Interval - CSZ) 0 Units
      let Lines := (Tiers.zipIdx.drop Position).map fun (Tier, Index) =>
        let Part : Quantity Dimensionless :=
          PRQ Interval / TRQ Interval * Unit.SPF * (Tier.RTS / Tier.IPW)
        let Payers := ", ".intercalate ((Units.take (Index + 1)).map (·.Name))
        s!"tier {Index + 1}: {FormatDecimal Tier.LowerSize.Value}..{FormatQuantity Tier.UpperSize}, \
          shared by {Payers}: {FormatPercentage Part}"
      "\n".intercalate
        (s!"{Name} is PCU {Position + 1} of {Units.length}: {Share} (A.9.1)" :: Lines)

def Modify (Interval : MarketInterval) (Name : String) (Change : GRF → GRF) : MarketInterval :=
  Interval.map fun Unit => if Unit.Name == Name then Change Unit else Unit

/-- What changes between two versions of an interval? -/
def Difference (Before After : MarketInterval) : String :=
  let Rows := Before.filterMap fun Unit =>
    let Old := RRS Before Unit.Name
    let New := RRS After Unit.Name
    if Old == New then none
    else some s!"{Unit.Name}\t{FormatPercentage Old} → {FormatPercentage New}"
  if Rows.isEmpty then "no change" else "\n".intercalate Rows

/-- What if this unit were scheduled at this many MW? -/
def WhatIf (Interval : MarketInterval) (Name : String) (Scheduled : Quantity Power) : String :=
  Difference Interval
    (Modify Interval Name fun Unit => { Unit with Size := SizeFromSchedule Scheduled })

/-- Smallest whole-MW schedule in `0..Maximum` at which the unit's share reaches
`Target`. A plain scan, so it assumes nothing about monotonicity. -/
def SmallestScheduleReaching (Interval : MarketInterval) (Name : String) (Target : Quantity Dimensionless)
    (Maximum : Nat := 1000) : Option Nat :=
  (List.range (Maximum + 1)).find? fun Megawatts =>
    let Changed := Modify Interval Name fun Unit => { Unit with Size := SizeFromSchedule ((Megawatts : Rat) * MW) }
    decide (Target ≤ RRS Changed Name)

end ReserveResponsibilityShares
