import ReserveResponsibilityShares

/-! Open in an editor and put the cursor on a command to see the answer.
The data here is invented. -/
open ReserveResponsibilityShares

def Example : MarketInterval :=
  [ { Name := "CCGT1", Size := 200 * MWh, StandingProbabilityOfFailure := ⟨2/1000⟩ },
    { Name := "CCGT2", Size := 180 * MWh, StandingProbabilityOfFailure := ⟨4/1000⟩ },
    { Name := "CCGT3", Size := 150 * MWh, StandingProbabilityOfFailure := ⟨1/1000⟩ },
    { Name := "GT1",   Size := 40 * MWh,  StandingProbabilityOfFailure := ⟨10/1000⟩ },
    { Name := "SOLAR", Size := 3 * MWh,   StandingProbabilityOfFailure := ⟨1/1000⟩ },
    { Name := "EMB1",  Size := 20 * MWh,  StandingProbabilityOfFailure := ⟨1/1000⟩,
      IsSecondaryContingencyUnit := true } ]

#eval IO.println (Report Example)
#eval IO.println (Why Example "CCGT2")
-- What if CCGT1 were scheduled at 340 MW?
#eval IO.println (WhatIf Example "CCGT1" (340 * MW))
-- What if EMB1 were not secondary?
#eval IO.println (Difference Example
  (Modify Example "EMB1" fun Unit => { Unit with IsSecondaryContingencyUnit := false }))
-- What if CCGT1 were not scheduled at all?
#eval IO.println (WhatIf Example "CCGT1" (0 * MW))
-- At what schedule does CCGT3 start paying 25 %?
#eval SmallestScheduleReaching Example "CCGT3" ⟨1/4⟩

-- Money: invented cost of reserve for the interval.
def Cost : Quantity SingaporeMoney := 10000 * SGD
#eval IO.println (Invoice Example Cost)

-- A cost quoted in another currency needs a rate, and the rate has a unit.
def ExchangeRate : Quantity (SingaporeMoney.Divide UnitedStatesMoney) := ⟨13/10⟩
def Converted : Quantity SingaporeMoney := ExchangeRate * ((7500 : Rat) * USD)
#guard Converted = 9750 * SGD

-- Every definition in `Rules.lean` can be asked for by name.
def Input : Appendix7A.Data := RuleInput Example Cost
#eval Appendix7A.Checks Input
#eval (Appendix7A.TierSizes Input).map fun Size =>
  (FormatQuantity Size, FormatDecimal (Appendix7A.IntervalProbabilityWeight Input Size).Value)
#eval FormatQuantity (Appendix7A.ReserveCharge Input "CCGT2") 2

-- These do not type check, and the build verifies that they do not.
#check_failure Cost + (7500 : Rat) * USD
#check_failure CSZ + (5 : Rat) * MW
#check_failure (PRQ Example + Cost)
#check_failure SizeFromSchedule MWh

example : Total ((ReserveCharges Example Cost).map (·.2)) = Cost :=
  ChargesRecoverReserveCost _ (by decide +native) _

-- These are checked at build time, exactly, not to a tolerance.
example : WellPosed Example := by decide +native
example : Total ((AllShares Example).map (·.2)) = 1 :=
  SharesSumToOne _ (by decide +native)
#guard RRS Example "SOLAR" = 0
#guard RRS Example "EMB1" = ⟨1/11⟩
#guard Total (["CCGT1", "CCGT2", "CCGT3", "GT1"].map (RRS Example)) = ⟨10/11⟩

#print axioms ReserveResponsibilityShares.ChargesRecoverReserveCost
