import ReserveResponsibilityShares.RuleLanguage

/-! Appendix 7A, as rules. -/
namespace ReserveResponsibilityShares

rules Appendix7A where
  set GenerationRegisteredFacilities alias GRF;
  set SecondaryContingencyUnits alias SCU within GRF;

  param ScheduledPower {GRF} [MW];
  param StandingProbabilityOfFailure alias SPF {GRF};
  param ReserveCost [SGD];

  -- A.2
  param DispatchPeriod [h] := 0.5 [h];
  param CutOffSize alias CSZ [MWh] := 5 [MWh];
  param Size alias SZ {g in GRF} [MWh] := DispatchPeriod * ScheduledPower[g];

  -- A.4
  set PrimaryContingencyUnits alias PCU := {g in GRF diff SCU : SZ[g] > CSZ};
  set TierSizes alias TIER ordered := setof {g in PCU} SZ[g];

  -- A.5
  param PrimaryReserveRequirement alias PRQ [MWh] :=
    if card(TIER) > 0 then last(TIER) else 0;
  param TotalReserveRequirement alias TRQ [MWh] := PRQ + sum {g in SCU} SZ[g];

  -- A.6 and A.7
  param ReserveTierQuantity alias RTQ {t in TIER} [MWh] :=
    t - (if ord(t, TIER) = 1 then CSZ else prev(t, TIER));
  param ReserveTierShare alias RTS {t in TIER} := RTQ[t] / (PRQ - CSZ);
  param IntervalProbabilityWeight alias IPW {t in TIER} :=
    sum {g in PCU : SZ[g] >= t} SPF[g];
  check {t in TIER} : IPW[t] > 0;

  -- A.8 and A.9
  param ReserveResponsibilityShare alias RRS {g in GRF} :=
    if g in SCU then SZ[g] / TRQ
    else if g in PCU then
      PRQ / TRQ * SPF[g] * sum {t in TIER : t <= SZ[g]} RTS[t] / IPW[t]
    else 0;
  check : TRQ > 0;
  check : sum {g in GRF} RRS[g] = 1;

  -- Money
  param ReserveCharge {g in GRF} [SGD] := RRS[g] * ReserveCost;

end ReserveResponsibilityShares
