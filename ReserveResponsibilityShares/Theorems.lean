import ReserveResponsibilityShares.Model

namespace ReserveResponsibilityShares

open Quantity

@[simp] theorem TotalOfEmpty {Of : Dimension} : (Total ([] : List (Quantity Of))) = 0 := rfl
@[simp] theorem TotalOfCons {Of : Dimension} (Head : Quantity Of) (Tail) :
    Total (Head :: Tail) = Head + Total Tail := rfl

theorem TotalOfAppend {Of : Dimension} (Left Right : List (Quantity Of)) :
    (Total (Left ++ Right)).Value = (Total Left).Value + (Total Right).Value := by
  induction Left with
  | nil => simp [Rat.zero_add]
  | cons Head Tail Induction => simp [Induction, Rat.add_assoc]

/-- The exchange of summation, as an induction down the tiers. -/
theorem PrimarySharesTelescope (PrimaryFraction : Quantity Dimensionless)
    (TierSpan : Quantity Energy) :
    ∀ (Units : List GRF) (WeightAbove : Quantity Dimensionless), 0 ≤ WeightAbove.Value →
      (∀ Unit ∈ Units, 0 ≤ Unit.SPF.Value) →
      (∀ Unit, Units.head? = some Unit → 0 < WeightAbove.Value + Unit.SPF.Value) →
      (Total ((ORS PrimaryFraction TierSpan WeightAbove Units).map (·.2))).Value
          + PrimaryFraction.Value * WeightAbove.Value
            * (SumOfWeightedTierShares (ReserveTiers TierSpan WeightAbove Units)).Value
        = PrimaryFraction.Value
          * (((NextOrderedSize Units).Value - CSZ.Value) / TierSpan.Value) := by
  intro Units
  induction Units with
  | nil =>
    intros
    simp only [ORS, OrderedReserveShares, ReserveTiers, SumOfWeightedTierShares,
      NextOrderedSize, List.map_nil, TotalOfEmpty, ValueOfZero]
    grind
  | cons Unit Smaller Induction =>
    intro WeightAbove NonNegative Probabilities Head
    have Positive : 0 < WeightAbove.Value + Unit.SPF.Value := Head Unit rfl
    have Rest : ∀ Other ∈ Smaller, 0 ≤ Other.SPF.Value :=
      fun Other Member => Probabilities Other (List.mem_cons_of_mem _ Member)
    have Next : ∀ Other, Smaller.head? = some Other →
        0 < (WeightAbove + Unit.SPF).Value + Other.SPF.Value := by
      intro Other IsHead
      have := Rest Other (List.mem_of_head? IsHead)
      simp only [ValueOfAdd]
      grind
    have Step := Induction (WeightAbove + Unit.SPF) (by simp only [ValueOfAdd]; grind) Rest Next
    simp only [ORS, OrderedReserveShares, ReserveTiers, SumOfWeightedTierShares,
      NextOrderedSize, List.map_cons, TotalOfCons, ValueOfAdd, ValueOfSubtract,
      ValueOfMultiply, ValueOfDivide, ReserveTier.RTS, ReserveTier.IPW] at Step ⊢
    grind

theorem LargestUnitExceedsCutOff (Interval : MarketInterval) (Unit : GRF)
    (IsHead : (PCUs Interval).head? = some Unit) : CSZ.Value < Unit.SZ.Value := by
  have Member : Unit ∈ Interval.filter IsPCU := List.mem_mergeSort.mp (List.mem_of_head? IsHead)
  have Primary := (List.mem_filter.mp Member).2
  simp [IsPCU, IsPrimaryContingencyUnit] at Primary
  exact Primary.2

theorem PrimarySharesTotal (Interval : MarketInterval) (Valid : WellPosed Interval) :
    (Total ((ORS (PRQ Interval / TRQ Interval) (PRQ Interval - CSZ) 0
        (PCUs Interval)).map (·.2))).Value
      = (PRQ Interval).Value / (TRQ Interval).Value := by
  have Probabilities : ∀ Unit ∈ PCUs Interval, 0 ≤ Unit.SPF.Value := fun Unit Member =>
    Valid.NonNegativeFailureProbabilities Unit
      (List.mem_filter.mp (List.mem_mergeSort.mp Member)).1
  have Telescope := PrimarySharesTelescope (PRQ Interval / TRQ Interval) (PRQ Interval - CSZ)
    (PCUs Interval) 0 (by simp) Probabilities
    (fun Unit IsHead => by
      have := (LessIff _ _).mp (Valid.LargestUnitCanFail Unit IsHead)
      simp only [ValueOfZero] at this ⊢
      grind)
  simp only [ValueOfDivide, ValueOfSubtract, ValueOfZero] at Telescope
  cases Largest : (PCUs Interval).head? with
  | none =>
    have Empty : PCUs Interval = [] := List.head?_eq_none_iff.mp Largest
    have Zero : (PRQ Interval).Value = 0 := by simp [PRQ, PrimaryReserveRequirement, Largest]
    simp only [Empty, ORS, OrderedReserveShares, List.map_nil, TotalOfEmpty, ValueOfZero, Zero]
    grind
  | some Unit =>
    have Exceeds := LargestUnitExceedsCutOff Interval Unit Largest
    have Requirement : PRQ Interval = Unit.SZ := by
      simp [PRQ, PrimaryReserveRequirement, Largest]
    have Top : NextOrderedSize (PCUs Interval) = Unit.SZ := by
      cases Units : PCUs Interval with
      | nil => simp [Units] at Largest
      | cons First Others =>
        simp [Units] at Largest
        simp [NextOrderedSize, Largest]
    rw [Top, ← Requirement] at Telescope
    rw [← Requirement] at Exceeds
    grind

theorem SecondarySharesTotal (Interval : MarketInterval) :
    (Total (((Interval.filter (·.IsSCU)).map fun Unit =>
        (Unit, SecondaryContingencyUnitShare Interval Unit)).map (·.2))).Value
      = (SRQ Interval).Value / (TRQ Interval).Value := by
  unfold SRQ SecondaryReserveRequirement SecondaryContingencyUnitShare
  generalize TRQ Interval = Requirement
  induction Interval with
  | nil => simp; grind
  | cons Unit Others Induction =>
    by_cases Secondary : Unit.IsSCU <;> by_cases Positive : 0 < Unit.SZ <;>
      simp [Secondary, Positive] at Induction ⊢ <;> grind

theorem ZeroSharesTotal (Units : List GRF) :
    (Total ((Units.map fun Unit => (Unit, (0 : Quantity Dimensionless))).map (·.2))).Value
      = 0 := by
  induction Units with
  | nil => rfl
  | cons Unit Others Induction =>
    simp at Induction ⊢
    simp [Induction, Rat.zero_add]

/-- The shares of all units add up to 1, for every well-posed interval. -/
theorem SharesSumToOne (Interval : MarketInterval) (Valid : WellPosed Interval) :
    Total ((AllShares Interval).map (·.2)) = 1 := by
  have Positive := (LessIff _ _).mp Valid.PositiveTotalReserveRequirement
  apply Extensionality
  simp only [AllShares, List.map_append, TotalOfAppend, SecondarySharesTotal,
    PrimarySharesTotal Interval Valid, ZeroSharesTotal, ValueOfOne]
  unfold TRQ TotalReserveRequirement at *
  simp only [ValueOfAdd, ValueOfZero] at *
  grind

theorem TotalOfScaled (Entries : List (GRF × Quantity Dimensionless))
    (Cost : Quantity SingaporeMoney) :
    (Total (Entries.map fun Entry => (Entry.2 * Cost : Quantity SingaporeMoney))).Value
      = (Total (Entries.map (·.2))).Value * Cost.Value := by
  induction Entries with
  | nil => simp [Rat.zero_mul]
  | cons Head Tail Induction =>
    simp only [List.map_cons, TotalOfCons, ValueOfAdd, Induction, Rat.add_mul]
    rfl

/-- The charges recover the reserve cost exactly: no surplus, no shortfall. -/
theorem ChargesRecoverReserveCost (Interval : MarketInterval) (Valid : WellPosed Interval)
    (Cost : Quantity SingaporeMoney) :
    Total ((ReserveCharges Interval Cost).map (·.2)) = Cost := by
  apply Extensionality
  have Scaled := TotalOfScaled (AllShares Interval) Cost
  rw [SharesSumToOne Interval Valid, ValueOfOne, Rat.one_mul] at Scaled
  simpa [ReserveCharges, List.map_map, Function.comp_def] using Scaled

end ReserveResponsibilityShares
