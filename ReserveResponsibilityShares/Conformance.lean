import ReserveResponsibilityShares.Rules

/-! The rules as written in the rule language against the proved reference model,
compared exactly on generated intervals. A test, not a proof of equivalence. -/
namespace ReserveResponsibilityShares

/-- The rule language's inputs, from an interval of the reference model. -/
def RuleInput (Interval : MarketInterval) (ReserveCost : Quantity SingaporeMoney) :
    Appendix7A.Data where
  GenerationRegisteredFacilities := Interval.map (·.Name)
  SecondaryContingencyUnits := (Interval.filter (·.IsSCU)).map (·.Name)
  ScheduledPower Name :=
    ⟨(((Interval.find? (·.Name == Name)).map (·.SZ.Value)).getD 0) * 2⟩
  StandingProbabilityOfFailure Name :=
    ((Interval.find? (·.Name == Name)).map (·.SPF)).getD 0
  ReserveCost := ReserveCost

def Agrees (Interval : MarketInterval) : Bool :=
  let Input := RuleInput Interval ((10000 : Rat) * SGD)
  Appendix7A.Checks Input
    && Interval.all fun Unit =>
      Appendix7A.ReserveResponsibilityShare Input Unit.Name == RRS Interval Unit.Name

/-- Deterministic pseudo-random intervals of 1 to 8 units, with ties, small
units and secondary units. -/
def Generated (Seed : Nat) : MarketInterval :=
  let Draw (Index Salt Range : Nat) :=
    (((Seed * 7919 + Index * 104729 + Salt * 1299709) * 2654435761) % 4294967296 / 65536) % Range
  (List.range (1 + Draw 0 0 8)).map fun Index =>
    { Name := s!"Unit{Index}"
      Size := (5 * Draw Index 1 40 : Nat) * MWh
      StandingProbabilityOfFailure := ⟨(1 + Draw Index 2 9 : Nat) / 1000⟩
      IsSecondaryContingencyUnit := Draw Index 3 5 == 0 }

/-- Generated intervals on which the appendix is defined. -/
def Cases : List MarketInterval :=
  ((List.range 500).map Generated).filter fun Interval => decide (WellPosed Interval)

#eval Cases.length
#guard 400 < Cases.length
#guard Cases.all Agrees

end ReserveResponsibilityShares
