import Lean4BRMS.RuleLanguage

/-! Appendix 7A (1 January 2026), as rules. This is the only statement of the
appendix: the theorems, the command line and the questions all run on it.
Primary units are grouped into tiers by distinct size, so equal sizes need no
tie-break. -/
namespace ReserveResponsibilityShares
open Lean4BRMS

rules Appendix7A where
  set GenerationRegisteredFacilities alias GRF;
  set SecondaryContingencyUnits alias SCU within GRF;

  param ScheduledPower {GRF} [MW];
  param StandingProbabilityOfFailure alias SPF {GRF};
  param ReserveCost [SGD];

  -- A.2
  param DispatchPeriod [h] := 0.5 [h];
  param CutOffSize alias CSZ [MWh] := 5 [MWh];
  func Size alias SZ {g in GRF} [MWh] := DispatchPeriod * ScheduledPower[g];

  -- A.4
  set PrimaryContingencyUnits alias PCU := {g in GRF diff SCU : SZ[g] > CSZ};
  set TierSizes alias TIER ordered := setof {g in PCU} SZ[g];

  -- A.5
  func PrimaryReserveRequirement alias PRQ [MWh] :=
    if card(TIER) > 0 then last(TIER) else 0;
  func SecondaryReserveRequirement alias SRQ [MWh] := sum {g in GRF : g in SCU} SZ[g];
  func TotalReserveRequirement alias TRQ [MWh] := PRQ + SRQ;

  -- A.6 and A.7
  func ReserveTierQuantity alias RTQ {t in TIER} [MWh] :=
    t - (if ord(t, TIER) = 1 then CSZ else prev(t, TIER));
  func ReserveTierShare alias RTS {t in TIER} := RTQ[t] / (PRQ - CSZ);
  func IntervalProbabilityWeight alias IPW {t in TIER} :=
    sum {g in PCU : SZ[g] >= t} SPF[g];
  require {g in GRF} : SZ[g] >= 0;
  require {g in GRF} : SPF[g] >= 0;
  require {t in TIER} : IPW[t] > 0;

  -- A.8 and A.9
  func ReserveResponsibilityShare alias RRS {g in GRF} :=
    if g in SCU then SZ[g] / TRQ
    else if g in PCU then
      PRQ / TRQ * SPF[g] * sum {t in TIER : t <= SZ[g]} RTS[t] / IPW[t]
    else 0;
  require : TRQ > 0;
  check : sum {g in GRF} RRS[g] = 1;

  -- Money
  func ReserveCharge {g in GRF} [SGD] := RRS[g] * ReserveCost;

end ReserveResponsibilityShares
