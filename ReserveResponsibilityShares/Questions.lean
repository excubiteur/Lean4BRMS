import ReserveResponsibilityShares.Parse
import Lean4BRMS.Text

/-! Questions to put to an interval. Every figure comes from the rules. -/
namespace ReserveResponsibilityShares
open Lean4BRMS

/-- Who pays what? -/
def Report (Interval : Appendix7A.Data) : String :=
  let SZ := Appendix7A.Size Interval
  let PCU := Appendix7A.PrimaryContingencyUnits Interval
  let RRS := Appendix7A.ReserveResponsibilityShare Interval
  let Header :=
    s!"PRQ {FormatQuantity (Appendix7A.PrimaryReserveRequirement Interval)}  \
      SRQ {FormatQuantity (Appendix7A.SecondaryReserveRequirement Interval)}  \
      TRQ {FormatQuantity (Appendix7A.TotalReserveRequirement Interval)}"
  let Rows := Interval.GenerationRegisteredFacilities.map fun Name =>
    let Kind := if Interval.SecondaryContingencyUnits.contains Name then "SCU"
      else if PCU.contains Name then "PCU" else "-"
    s!"{Name}\t{Kind}\t{FormatQuantity (SZ Name)}\t{FormatPercentage (RRS Name)}"
  "\n".intercalate (Header :: Rows)

/-- Why does this unit pay that? -/
def Why (Interval : Appendix7A.Data) (Name : UnitId) : String :=
  if !Interval.GenerationRegisteredFacilities.contains Name then s!"no unit '{Name}'" else
  let SZ := Appendix7A.Size Interval
  let PCU := Appendix7A.PrimaryContingencyUnits Interval
  let TRQ := Appendix7A.TotalReserveRequirement Interval
  let Share := FormatPercentage (Appendix7A.ReserveResponsibilityShare Interval Name)
  if Interval.SecondaryContingencyUnits.contains Name then
    s!"{Name} is an SCU: SZ / TRQ = {FormatQuantity (SZ Name)} / {FormatQuantity TRQ} \
      = {Share} (A.8.1)"
  else if !PCU.contains Name then
    s!"{Name}: size {FormatQuantity (SZ Name)} is not above CSZ, so it pays no reserve (A.4.1)"
  else
    let PRQ := Appendix7A.PrimaryReserveRequirement Interval
    let Lines := (Appendix7A.TierSizes Interval).reverse.zipIdx.filterMap fun (Tier, Index) =>
      if Tier ≤ SZ Name then
        let Lower := Tier - Appendix7A.ReserveTierQuantity Interval Tier
        let Part : Quantity Dimensionless :=
          PRQ / TRQ * Interval.StandingProbabilityOfFailure Name *
            (Appendix7A.ReserveTierShare Interval Tier
              / Appendix7A.IntervalProbabilityWeight Interval Tier)
        let Payers := ", ".intercalate ((PCU.filter fun Other => decide (Tier ≤ SZ Other)).map (·.Name))
        some s!"tier {Index + 1}: {FormatDecimal Lower.Value}..{FormatQuantity Tier}, \
          shared by {Payers}: {FormatPercentage Part}"
      else none
    "\n".intercalate (s!"{Name} is a PCU: {Share} (A.9.1)" :: Lines)

def WithSchedule (Interval : Appendix7A.Data) (Name : UnitId) (Scheduled : Quantity Power) :
    Appendix7A.Data :=
  { Interval with ScheduledPower := fun Other =>
      if Other == Name then Scheduled else Interval.ScheduledPower Other }

def WithoutSecondary (Interval : Appendix7A.Data) (Name : UnitId) : Appendix7A.Data :=
  { Interval with
    SecondaryContingencyUnits := Interval.SecondaryContingencyUnits.filter (· != Name) }

/-- What changes between two versions of an interval? -/
def Difference (Before After : Appendix7A.Data) : String :=
  let Old := Appendix7A.ReserveResponsibilityShare Before
  let New := Appendix7A.ReserveResponsibilityShare After
  let Rows := Before.GenerationRegisteredFacilities.filterMap fun Name =>
    if Old Name == New Name then none
    else some s!"{Name}\t{FormatPercentage (Old Name)} → {FormatPercentage (New Name)}"
  if Rows.isEmpty then "no change" else "\n".intercalate Rows

/-- What if this unit were scheduled differently? -/
def WhatIf (Interval : Appendix7A.Data) (Name : UnitId) (Scheduled : Quantity Power) : String :=
  Difference Interval (WithSchedule Interval Name Scheduled)

/-- How much money, and at what effective price per MWh of the unit's size? -/
def Invoice (Interval : Appendix7A.Data) (ReserveCost : Quantity SingaporeMoney) : String :=
  let Priced := { Interval with ReserveCost := ReserveCost }
  let Charges := Appendix7A.ReserveCharge Priced
  let SZ := Appendix7A.Size Priced
  let Rows := Priced.GenerationRegisteredFacilities.map fun Name =>
    let Rate := if 0 < SZ Name then FormatQuantity (Charges Name / SZ Name) 2 else "-"
    s!"{Name}\t{FormatQuantity (Charges Name) 2}\t{Rate}"
  "\n".intercalate (s!"Reserve cost {FormatQuantity ReserveCost 2}" :: Rows)

/-- Smallest whole-MW schedule in `0..Maximum` at which the unit's share reaches
`Target`. A plain scan, so it assumes nothing about monotonicity. -/
def SmallestScheduleReaching (Interval : Appendix7A.Data) (Name : UnitId)
    (Target : Quantity Dimensionless) (Maximum : Nat := 1000) : Option Nat :=
  (List.range (Maximum + 1)).find? fun Megawatts =>
    let Changed := WithSchedule Interval Name ((Megawatts : Rat) * MW)
    decide (Target ≤ Appendix7A.ReserveResponsibilityShare Changed Name)

end ReserveResponsibilityShares
