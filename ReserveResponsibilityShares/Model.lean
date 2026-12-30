import ReserveResponsibilityShares.Units

/-! Appendix 7A (1 January 2026), in exact rational arithmetic.

Every definition has a spelled-out name. Where the appendix gives an
abbreviation, it follows as an alias, and the formulas are written with it. -/
namespace ReserveResponsibilityShares

/-- A.2.1.3 -/
def CutOffSize : Quantity Energy := 5 * MWh
abbrev CSZ := CutOffSize

/-- A unit in one settlement interval. Also stands for an IRF (A.1.2). -/
structure GenerationRegisteredFacility where
  Name : String
  /-- A.2.1.1 -/
  Size : Quantity Energy
  /-- A.7.2 -/
  StandingProbabilityOfFailure : Quantity Dimensionless
  /-- A.3 -/
  IsSecondaryContingencyUnit : Bool := false
  deriving Repr, Inhabited

abbrev GRF := GenerationRegisteredFacility
abbrev GenerationRegisteredFacility.SZ (Unit : GRF) : Quantity Energy := Unit.Size
abbrev GenerationRegisteredFacility.SPF (Unit : GRF) : Quantity Dimensionless := Unit.StandingProbabilityOfFailure
abbrev GenerationRegisteredFacility.IsSCU (Unit : GRF) : Bool := Unit.IsSecondaryContingencyUnit

abbrev MarketInterval := List GRF

/-- A.2.1.1: ½ h × scheduled power. The type checker confirms the result is energy. -/
def SizeFromSchedule (Scheduled : Quantity Power) : Quantity Energy :=
  ((1 / 2 : Rat) * Hour) * Scheduled

/-- Only quantities of one unit can be added up. -/
def Total {Of : Dimension} (Values : List (Quantity Of)) : Quantity Of := Values.foldr (· + ·) 0

/-- A.4.1 -/
def IsPrimaryContingencyUnit (Unit : GRF) : Bool := !Unit.IsSCU && decide (CSZ < Unit.SZ)
abbrev IsPCU := IsPrimaryContingencyUnit

/-- A.4.2: by decreasing size. The sort is stable, so ties keep input order. -/
def PrimaryContingencyUnits (Interval : MarketInterval) : List GRF :=
  (Interval.filter IsPCU).mergeSort fun Left Right => decide (Right.SZ ≤ Left.SZ)
abbrev PCUs := PrimaryContingencyUnits

/-- A.5.1; zero when there is no PCU, a case the appendix does not cover. -/
def PrimaryReserveRequirement (Interval : MarketInterval) : Quantity Energy :=
  ((PCUs Interval).head?.map (·.SZ)).getD 0
abbrev PRQ := PrimaryReserveRequirement

/-- A.5.2 -/
def SecondaryReserveRequirement (Interval : MarketInterval) : Quantity Energy :=
  Total ((Interval.filter fun Unit => Unit.IsSCU && decide (0 < Unit.SZ)).map (·.SZ))
abbrev SRQ := SecondaryReserveRequirement

/-- A.5.3 -/
def TotalReserveRequirement (Interval : MarketInterval) : Quantity Energy := SRQ Interval + PRQ Interval
abbrev TRQ := TotalReserveRequirement

/-- OSZ(z+1), with OSZ(Z+1) ≡ CSZ (A.6.2). `Smaller` lists the units below z. -/
def NextOrderedSize : List GRF → Quantity Energy
  | [] => CSZ
  | Unit :: _ => Unit.SZ

/-- A.6 and A.7 -/
structure ReserveTier where
  UpperSize : Quantity Energy
  LowerSize : Quantity Energy
  ReserveTierQuantity : Quantity Energy
  ReserveTierShare : Quantity Dimensionless
  IntervalProbabilityWeight : Quantity Dimensionless
  deriving Repr, Inhabited

abbrev ReserveTier.RTQ (Tier : ReserveTier) : Quantity Energy := Tier.ReserveTierQuantity
abbrev ReserveTier.RTS (Tier : ReserveTier) : Quantity Dimensionless := Tier.ReserveTierShare
abbrev ReserveTier.IPW (Tier : ReserveTier) : Quantity Dimensionless := Tier.IntervalProbabilityWeight

/-- Tiers from the top down. `TierSpan` is PRQ − CSZ. -/
def ReserveTiers (TierSpan : Quantity Energy) (WeightAbove : Quantity Dimensionless) : List GRF → List ReserveTier
  | [] => []
  | Unit :: Smaller =>
    let RTQ := Unit.SZ - NextOrderedSize Smaller
    let RTS : Quantity Dimensionless := RTQ / TierSpan
    let IPW := WeightAbove + Unit.SPF
    ⟨Unit.SZ, NextOrderedSize Smaller, RTQ, RTS, IPW⟩ :: ReserveTiers TierSpan IPW Smaller

/-- Σ RTS(j) / IPW(j), the sum in A.9.1. -/
def SumOfWeightedTierShares (Tiers : List ReserveTier) : Quantity Dimensionless :=
  Total (Tiers.map fun Tier => (Tier.RTS / Tier.IPW : Quantity Dimensionless))

/-- A.9.1 for each PCU, largest first. `PrimaryFraction` is PRQ / TRQ. -/
def OrderedReserveShares (PrimaryFraction : Quantity Dimensionless)
    (TierSpan : Quantity Energy) (WeightAbove : Quantity Dimensionless) :
    List GRF → List (GRF × Quantity Dimensionless)
  | [] => []
  | Unit :: Smaller =>
    let IPF := Unit.SPF
    let ORS : Quantity Dimensionless := PrimaryFraction * IPF *
      SumOfWeightedTierShares (ReserveTiers TierSpan WeightAbove (Unit :: Smaller))
    (Unit, ORS) :: OrderedReserveShares PrimaryFraction TierSpan (WeightAbove + IPF) Smaller
abbrev ORS := OrderedReserveShares

/-- A.8.1 -/
def SecondaryContingencyUnitShare (Interval : MarketInterval) (Unit : GRF) : Quantity Dimensionless :=
  if 0 < Unit.SZ then Unit.SZ / TRQ Interval else 0

/-- Every unit with its share: SCUs, PCUs, then the rest. -/
def AllShares (Interval : MarketInterval) : List (GRF × Quantity Dimensionless) :=
  (Interval.filter (·.IsSCU)).map (fun Unit => (Unit, SecondaryContingencyUnitShare Interval Unit))
  ++ ORS (PRQ Interval / TRQ Interval) (PRQ Interval - CSZ) 0 (PCUs Interval)
  ++ (Interval.filter fun Unit => !Unit.IsSCU && !IsPCU Unit).map (fun Unit => (Unit, 0))

def ReserveResponsibilityShare (Interval : MarketInterval) (Name : String) : Quantity Dimensionless :=
  (((AllShares Interval).find? fun Entry => Entry.1.Name == Name).map (·.2)).getD 0
abbrev RRS := ReserveResponsibilityShare

/-- What the appendix needs, but does not say, for the shares to be defined. -/
structure WellPosed (Interval : MarketInterval) : Prop where
  NonNegativeFailureProbabilities : ∀ Unit ∈ Interval, 0 ≤ Unit.SPF
  LargestUnitCanFail : ∀ Unit, (PCUs Interval).head? = some Unit → 0 < Unit.SPF
  PositiveTotalReserveRequirement : 0 < TRQ Interval

instance (Interval : MarketInterval) : Decidable (WellPosed Interval) :=
  decidable_of_iff
    ((∀ Unit ∈ Interval, 0 ≤ Unit.SPF)
      ∧ (∀ Unit, (PCUs Interval).head? = some Unit → 0 < Unit.SPF)
      ∧ 0 < TRQ Interval)
    ⟨fun ⟨A, B, C⟩ => ⟨A, B, C⟩, fun ⟨A, B, C⟩ => ⟨A, B, C⟩⟩

/-! Money. Appendix 7A allocates a cost; the cost itself comes from outside it. -/

/-- Each unit's share of the reserve cost of one settlement interval. -/
def ReserveCharges (Interval : MarketInterval) (ReserveCost : Quantity SingaporeMoney) :
    List (GRF × Quantity SingaporeMoney) :=
  (AllShares Interval).map fun Entry => (Entry.1, Entry.2 * ReserveCost)

def ReserveCharge (Interval : MarketInterval) (ReserveCost : Quantity SingaporeMoney)
    (Name : String) : Quantity SingaporeMoney :=
  RRS Interval Name * ReserveCost

end ReserveResponsibilityShares
