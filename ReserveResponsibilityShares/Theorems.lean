import ReserveResponsibilityShares.Parse

/-! Theorems about the rules in `Rules.lean` themselves. -/
namespace ReserveResponsibilityShares
open Lean4BRMS Lean4BRMS.Quantity Lean4BRMS.RuleLanguage

/-! ### Finite sums -/

def Sum {A : Type} (List : List A) (Term : A → Rat) : Rat :=
  List.foldr (fun Head Rest => Term Head + Rest) 0

variable {A B : Type}

@[simp] theorem SumNil (F : A → Rat) : Sum [] F = 0 := rfl
@[simp] theorem SumCons (H : A) (T : List A) (F : A → Rat) : Sum (H :: T) F = F H + Sum T F := rfl

theorem SumOfTotal {Of : Dimension} (L : List A) (F : A → Quantity Of) :
    (Total (L.map F)).Value = Sum L fun X => (F X).Value := by
  induction L with
  | nil => rfl
  | cons H T Step => simp [Step]

theorem SumCongr (L : List A) (F G : A → Rat) (Same : ∀ X ∈ L, F X = G X) :
    Sum L F = Sum L G := by
  induction L with
  | nil => rfl
  | cons H T Step =>
    rw [SumCons, SumCons, Same H (by simp), Step fun X M => Same X (List.mem_cons_of_mem _ M)]

theorem SumZero (L : List A) : Sum L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons H T Step => simp [Step, Rat.zero_add]

theorem SumAdd (L : List A) (F G : A → Rat) :
    Sum L (fun X => F X + G X) = Sum L F + Sum L G := by
  induction L with
  | nil => simp [Rat.zero_add]
  | cons H T Step => simp only [SumCons, Step]; grind

theorem SumScale (L : List A) (C : Rat) (F : A → Rat) :
    Sum L (fun X => C * F X) = C * Sum L F := by
  induction L with
  | nil => simp [Rat.mul_zero]
  | cons H T Step => simp only [SumCons, Step]; grind

theorem SumFilter (L : List A) (P : A → Bool) (F : A → Rat) :
    Sum (L.filter P) F = Sum L fun X => if P X then F X else 0 := by
  induction L with
  | nil => rfl
  | cons H T Step =>
    by_cases Holds : P H <;> simp [Holds, Step, Rat.zero_add]

theorem SumSwap (L : List A) (M : List B) (F : A → B → Rat) :
    Sum L (fun X => Sum M fun Y => F X Y) = Sum M (fun Y => Sum L fun X => F X Y) := by
  induction L with
  | nil => simp [SumZero]
  | cons H T Step => simp only [SumCons, Step, SumAdd]

/-! ### Sets without repeats -/

theorem EraseDupsNodup [BEq A] [LawfulBEq A] (L : List A) : L.eraseDups.Nodup := by
  generalize Size : L.length = N
  induction N using Nat.strongRecOn generalizing L with
  | ind N Step =>
    cases L with
    | nil => simp
    | cons H T =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨by simp [List.mem_eraseDups], ?_⟩
      refine Step _ ?_ _ rfl
      have := List.length_filter_le (fun X => !X == H) T
      simp at Size
      omega

theorem MemOrdered {Of : Dimension} (V : List (Quantity Of)) (X : Quantity Of) :
    X ∈ Ordered V ↔ X ∈ V := by
  simp [Ordered, List.mem_eraseDups, List.mem_mergeSort]

/-- Successive differences add up to the last member less the starting point. -/
theorem Telescope {Of : Dimension} :
    ∀ (L : List (Quantity Of)), L.Nodup → L ≠ [] → ∀ Start : Quantity Of,
      Sum L (fun T => T.Value
          - (if List.idxOf T L + 1 = 1 then Start else Predecessor T L).Value)
        = (L.getLast?.getD default).Value - Start.Value := by
  intro L
  induction L with
  | nil => intro _ H; exact absurd rfl H
  | cons H T Step =>
    intro Distinct _ Start
    obtain ⟨Fresh, Rest⟩ := List.nodup_cons.mp Distinct
    cases T with
    | nil => simp [Rat.add_zero]
    | cons Next More =>
      have Tail : Sum (Next :: More) (fun X => X.Value
            - (if List.idxOf X (H :: Next :: More) + 1 = 1 then Start
               else Predecessor X (H :: Next :: More)).Value)
          = Sum (Next :: More) (fun X => X.Value
            - (if List.idxOf X (Next :: More) + 1 = 1 then H
               else Predecessor X (Next :: More)).Value) := by
        refine SumCongr _ _ _ fun X Member => ?_
        have Different : (H == X) = false := by
          simp only [beq_eq_false_iff_ne]
          intro Same
          exact Fresh (Same ▸ Member)
        have Index : List.idxOf X (H :: Next :: More) = List.idxOf X (Next :: More) + 1 := by
          rw [List.idxOf_cons, Different]; rfl
        unfold Predecessor
        rw [Index]
        cases Position : List.idxOf X (Next :: More) with
        | zero => simp
        | succ K =>
          have Bound : K < (Next :: More).length := by
            have := List.idxOf_lt_length_of_mem Member
            omega
          simp [List.getElem?_eq_getElem Bound]
      have Head : List.idxOf H (H :: Next :: More) = 0 := by simp
      rw [SumCons, Tail, Step Rest (by simp) H, Head]
      simp only [Nat.zero_add, ite_true, List.getLast?_cons_cons]
      grind

/-! ### Appendix 7A -/

variable (D : Appendix7A.Data)

/-- A runway: tier weights paid for in proportion by those large enough to need
them recover exactly the sum of the tier shares. -/
theorem Runway {Id : Type} (Units : List Id) (Tiers : List (Quantity Energy))
    (Size Probability : Id → Rat) (TierShare TierWeight : Quantity Energy → Rat)
    (IsWeight : ∀ T ∈ Tiers,
      TierWeight T = Sum Units fun G => if T.Value ≤ Size G then Probability G else 0)
    (Positive : ∀ T ∈ Tiers, TierWeight T ≠ 0)
    (K : Rat) :
    Sum Units (fun G => K * Probability G
        * Sum Tiers (fun T => if T.Value ≤ Size G then TierShare T / TierWeight T else 0))
      = K * Sum Tiers TierShare := by
  have Spread : ∀ G, K * Probability G
        * Sum Tiers (fun T => if T.Value ≤ Size G then TierShare T / TierWeight T else 0)
      = Sum Tiers (fun T => K * (TierShare T / TierWeight T)
          * (if T.Value ≤ Size G then Probability G else 0)) := by
    intro G
    rw [← SumScale]
    refine SumCongr _ _ _ fun T _ => ?_
    split <;> grind
  rw [SumCongr _ _ _ fun G _ => Spread G, SumSwap, ← SumScale]
  refine SumCongr _ _ _ fun T Member => ?_
  rw [SumScale, ← IsWeight T Member]
  have := Positive T Member
  grind

/-- The shares of all units add up to 1 whenever the data meets the rules'
requirements. -/
theorem SharesSumToOne (Valid : Appendix7A.Requirements D = true) :
    Total (D.GenerationRegisteredFacilities.map (Appendix7A.ReserveResponsibilityShare D)) = 1 := by
  apply Extensionality
  rw [SumOfTotal, ValueOfOne]
  -- the sets and parameters of the rules, by their names
  let GRF := D.GenerationRegisteredFacilities
  let SCU := D.SecondaryContingencyUnits
  let SZ := Appendix7A.Size D
  let SPF := D.StandingProbabilityOfFailure
  let CSZ := Appendix7A.CutOffSize D
  let PCU := Appendix7A.PrimaryContingencyUnits D
  let TIER := Appendix7A.TierSizes D
  let PRQ := Appendix7A.PrimaryReserveRequirement D
  let SRQ := Appendix7A.SecondaryReserveRequirement D
  let TRQ := Appendix7A.TotalReserveRequirement D
  let RTS := Appendix7A.ReserveTierShare D
  let IPW := Appendix7A.IntervalProbabilityWeight D
  have PCUIs : PCU = (GRF.filter fun G => !SCU.contains G).filter
      (fun G => decide (CSZ < SZ G)) := rfl
  have TIERIs : TIER = Ordered (PCU.map SZ) := rfl
  -- what the requirements say
  simp only [Appendix7A.Requirements, Bool.true_and, Bool.and_eq_true] at Valid
  obtain ⟨⟨_, Weights⟩, Positive⟩ := Valid
  have WeightPositive : ∀ T ∈ TIER, (0 : Rat) < (IPW T).Value := fun T Member => by
    have := List.all_eq_true.mp Weights T Member
    exact (LessIff _ _).mp (of_decide_eq_true this)
  have TotalPositive : (0 : Rat) < TRQ.Value :=
    (LessIff _ _).mp (of_decide_eq_true Positive)
  have Split : TRQ.Value = PRQ.Value + SRQ.Value := rfl
  have Secondary : SRQ.Value = Sum GRF fun G => if SCU.contains G then (SZ G).Value else 0 := by
    have : SRQ.Value = (Total ((GRF.filter fun G => decide (SCU.contains G = true)).map SZ)).Value :=
      rfl
    rw [this, SumOfTotal, SumFilter]
    exact SumCongr _ _ _ fun G _ => by cases SCU.contains G <;> rfl
  -- each unit's share is its secondary part plus its primary part
  have Each : ∀ G ∈ GRF, (Appendix7A.ReserveResponsibilityShare D G).Value
      = (if SCU.contains G then (SZ G).Value / TRQ.Value else 0)
        + (if (!SCU.contains G && decide (CSZ < SZ G)) then
            PRQ.Value / TRQ.Value * (SPF G).Value * Sum TIER (fun T =>
              if T.Value ≤ (SZ G).Value then (RTS T).Value / (IPW T).Value else 0)
          else 0) := by
    intro G Member
    have Shape : Appendix7A.ReserveResponsibilityShare D G =
        InUnit Dimensionless
          (if SCU.contains G = true then SZ G / TRQ
           else if PCU.contains G = true then
             PRQ / TRQ * SPF G * Total ((TIER.filter fun T => decide (T ≤ SZ G)).map
               fun T => RTS T / IPW T)
           else 0) (by decide) := rfl
    have InPCU : PCU.contains G = (!SCU.contains G && decide (CSZ < SZ G)) := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, PCUIs]
      simp [List.mem_filter, Member]
      exact And.comm
    have Inner : (Total ((TIER.filter fun T => decide (T ≤ SZ G)).map
          fun T => RTS T / IPW T)).Value
        = Sum TIER fun T =>
            if T.Value ≤ (SZ G).Value then (RTS T).Value / (IPW T).Value else 0 := by
      rw [SumOfTotal, SumFilter]
      refine SumCongr _ _ _ fun T _ => ?_
      simp only [LessOrEqualIff, decide_eq_true_eq]
      rfl
    rw [Shape]
    show (if SCU.contains G = true then _ else if PCU.contains G = true then _ else _ :
      Quantity _).Value = _
    rw [InPCU]
    cases SCU.contains G
    · by_cases Large : CSZ < SZ G
      · simp [Large, Inner, Rat.zero_add]
      · simp [Large, Rat.zero_add]
    · simp [Rat.add_zero]
  rw [SumCongr _ _ _ Each, SumAdd]
  -- secondary units
  have Secondaries : Sum GRF (fun G => if SCU.contains G then (SZ G).Value / TRQ.Value else 0)
      = SRQ.Value / TRQ.Value := by
    rw [Secondary, Rat.div_def, Rat.mul_comm, ← SumScale]
    refine SumCongr _ _ _ fun G _ => ?_
    split <;> grind
  -- primary units: restrict the sum to them
  have Restrict : ∀ F : UnitId → Rat,
      Sum GRF (fun G => if (!SCU.contains G && decide (CSZ < SZ G)) then F G else 0)
        = Sum PCU F := by
    intro F
    rw [PCUIs, SumFilter, SumFilter]
    refine SumCongr _ _ _ fun G _ => ?_
    cases SCU.contains G <;> simp
  rw [Secondaries, Restrict]
  have IsWeight : ∀ T ∈ TIER, (IPW T).Value
      = Sum PCU fun G => if T.Value ≤ (SZ G).Value then (SPF G).Value else 0 := by
    intro T _
    have : (IPW T).Value
        = (Total ((PCU.filter fun G => decide (T ≤ SZ G)).map SPF)).Value := rfl
    rw [this, SumOfTotal, SumFilter]
    refine SumCongr _ _ _ fun G _ => ?_
    simp only [LessOrEqualIff, decide_eq_true_eq]
  have Recovered := Runway PCU TIER (fun G => (SZ G).Value) (fun G => (SPF G).Value)
    (fun T => (RTS T).Value) (fun T => (IPW T).Value) IsWeight
    (fun T M => by have := WeightPositive T M; grind) (PRQ.Value / TRQ.Value)
  rw [Recovered]
  -- the tier shares add up to 1, unless there is no primary unit
  have PRQIs : PRQ = InUnit Energy
      (if 0 < TIER.length then TIER.getLast?.getD default else 0) (by decide) := rfl
  by_cases Empty : TIER = []
  · have None : PRQ.Value = 0 := by rw [PRQIs, Empty]; rfl
    rw [Empty, SumNil]
    grind
  · have Last : PRQ.Value = (TIER.getLast?.getD default).Value := by
      rw [PRQIs, ite_eq_left (List.length_pos_iff.mpr Empty)]; rfl
    have Above : ∀ T ∈ TIER, CSZ.Value < T.Value := by
      intro T M
      rw [TIERIs, MemOrdered, List.mem_map] at M
      obtain ⟨G, Member, Same⟩ := M
      rw [PCUIs, List.mem_filter] at Member
      rw [← Same]
      exact (LessIff _ _).mp (of_decide_eq_true Member.2)
    have Exceeds : CSZ.Value < PRQ.Value := by
      rw [Last]
      refine Above _ ?_
      rw [List.getLast?_eq_some_getLast Empty]
      exact List.getLast_mem Empty
    have Distinct : TIER.Nodup := by rw [TIERIs]; exact EraseDupsNodup _
    have Widths : Sum TIER (fun T => (RTS T).Value) = 1 := by
      have Shape : ∀ T ∈ TIER, (RTS T).Value = (1 / (PRQ.Value - CSZ.Value)) *
          (T.Value - (if List.idxOf T TIER + 1 = 1 then CSZ else Predecessor T TIER).Value) := by
        intro T _
        have : (RTS T).Value
            = (T.Value - (if List.idxOf T TIER + 1 = 1 then CSZ else Predecessor T TIER).Value)
              / (PRQ.Value - CSZ.Value) := rfl
        rw [this]
        grind
      rw [SumCongr _ _ _ Shape, SumScale, Telescope TIER Distinct Empty CSZ, ← Last]
      grind
    rw [Widths]
    grind

/-- The charges recover the reserve cost exactly. -/
theorem ChargesRecoverReserveCost (Valid : Appendix7A.Requirements D = true) :
    Total (D.GenerationRegisteredFacilities.map (Appendix7A.ReserveCharge D)) = D.ReserveCost := by
  apply Extensionality
  have Shares := congrArg Quantity.Value (SharesSumToOne D Valid)
  rw [SumOfTotal, ValueOfOne] at Shares
  rw [SumOfTotal]
  have Each : ∀ G ∈ D.GenerationRegisteredFacilities, (Appendix7A.ReserveCharge D G).Value
      = D.ReserveCost.Value * (Appendix7A.ReserveResponsibilityShare D G).Value :=
    fun G _ => Rat.mul_comm _ _
  rw [SumCongr _ _ _ Each, SumScale, Shares, Rat.mul_one]

end ReserveResponsibilityShares
