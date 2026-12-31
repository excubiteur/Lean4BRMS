import ReserveResponsibilityShares

/-! Open in an editor and put the cursor on a command to see the answer.
The data here is invented. -/
open Lean4BRMS ReserveResponsibilityShares

def Example : Appendix7A.Data :=
  IntervalOf
    [ { Name := "CCGT1", ScheduledPower := 400 * MW, StandingProbabilityOfFailure := ⟨2/1000⟩ },
      { Name := "CCGT2", ScheduledPower := 360 * MW, StandingProbabilityOfFailure := ⟨4/1000⟩ },
      { Name := "CCGT3", ScheduledPower := 300 * MW, StandingProbabilityOfFailure := ⟨1/1000⟩ },
      { Name := "GT1",   ScheduledPower := 80 * MW,  StandingProbabilityOfFailure := ⟨10/1000⟩ },
      { Name := "SOLAR", ScheduledPower := 6 * MW,   StandingProbabilityOfFailure := ⟨1/1000⟩ },
      { Name := "EMB1",  ScheduledPower := 40 * MW,  StandingProbabilityOfFailure := ⟨1/1000⟩,
        IsSecondary := true } ]
    (10000 * SGD)

#eval IO.println (Report Example)
#eval IO.println (Why Example ⟨"CCGT2"⟩)
-- What if CCGT1 were scheduled at 340 MW?
#eval IO.println (WhatIf Example ⟨"CCGT1"⟩ (340 * MW))
-- What if EMB1 were not secondary?
#eval IO.println (Difference Example (WithoutSecondary Example ⟨"EMB1"⟩))
-- What if CCGT1 were not scheduled at all?
#eval IO.println (WhatIf Example ⟨"CCGT1"⟩ (0 * MW))
-- At what schedule does CCGT3 start paying 25 %?
#eval SmallestScheduleReaching Example ⟨"CCGT3"⟩ ⟨1/4⟩
#eval IO.println (Invoice Example (10000 * SGD))

-- Every definition in `Rules.lean` can be asked for by name.
#eval (Appendix7A.TierSizes Example).map fun Size =>
  (FormatQuantity Size,
   FormatDecimal (Appendix7A.IntervalProbabilityWeight Example Size).Value)

-- A cost quoted in another currency needs a rate, and the rate has a unit.
def ExchangeRate : Quantity (SingaporeMoney.Divide UnitedStatesMoney) := ⟨13/10⟩
def Converted : Quantity SingaporeMoney := ExchangeRate * ((7500 : Rat) * USD)
#guard Converted = 9750 * SGD

-- These do not type check, and the build verifies that they do not.
#check_failure Example.ReserveCost + (7500 : Rat) * USD
#check_failure Appendix7A.CutOffSize Example + (5 : Rat) * MW

-- The preconditions hold, so the theorems apply.
theorem ExampleValid : Appendix7A.Requirements Example = true := by decide +native
example : Total (Example.GenerationRegisteredFacilities.map
    (Appendix7A.ReserveResponsibilityShare Example)) = 1 :=
  SharesSumToOne _ ExampleValid

#guard Appendix7A.Checks Example
#guard Appendix7A.ReserveResponsibilityShare Example ⟨"SOLAR"⟩ = 0
#guard Appendix7A.ReserveResponsibilityShare Example ⟨"EMB1"⟩ = ⟨1/11⟩

#print axioms ReserveResponsibilityShares.SharesSumToOne
#print axioms ReserveResponsibilityShares.ChargesRecoverReserveCost
