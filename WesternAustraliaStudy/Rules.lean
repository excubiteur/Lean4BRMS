import Lean4BRMS.RuleLanguage

/-! A study of Appendix 2E, Calculation of Contingency Reserve Lower Share, as
drafted in the Cost Allocation Review exposure draft (CARWG papers, 29 August
2023). No claim is made about the WEM Rules, current or proposed. -/
open Lean4BRMS

rules Appendix2EStudy where
  set Facilities alias FAC;
  set UnmeteredLoads alias NDL within FAC;       -- loads without SCADA metering
  set NetworkContingencies alias NC;
  set CauserFacilities alias CAUSERS {NC} within FAC;

  param MeteredConsumption alias MC {FAC} [MWh];
  param NetworkRisk alias NR {NC} [MW];
  param ReserveCost [AUD];

  param Threshold alias THR [MW] := 120 [MW];                               -- 1.3
  func FacilityRisk alias RISK {g in FAC} [MW] := 6 * MC[g] / 1 [h];       -- 2.2
  set ApplicableFacilities alias APP := {g in FAC diff NDL : RISK[g] > THR}; -- 2.4
  set TierSizes alias TIER ordered := setof {g in APP} RISK[g];

  -- 3: runway above the threshold
  func LargestFacilityRisk alias LFR [MW] :=
    if count {g in APP} > 0 then last(TIER) else THR;
  func FacilityRunwayShare alias FRS {g in FAC} :=
    if g in APP then
      sum {t in TIER : t <= RISK[g]}
        (t - (if ord(t, TIER) = 1 then THR else prev(t, TIER)))
          / LFR / count {h in APP : RISK[h] >= t}
    else 0;
  func TotalRunwayShare alias TRS := sum {g in FAC} FRS[g];

  -- 4: the rest, by consumption capped at the threshold
  func DeemedConsumption alias DC {g in FAC} [MW] :=
    if g in NDL then RISK[g] else if RISK[g] > THR then THR else RISK[g];
  func FacilityThresholdShare alias FTS {g in FAC} :=
    DC[g] / sum {h in FAC} DC[h];
  func FacilityShare alias FS {g in FAC} := FRS[g] + (1 - TRS) * FTS[g];    -- 5.1

  -- 6: a runway among the causers of each applicable network contingency
  set ApplicableContingencies alias ANC := {n in NC : NR[n] > 0};
  func LargestNetworkRisk alias LNR [MW] := max {n in ANC} NR[n];
  set BindingContingencies alias BIND := {n in ANC : NR[n] = LNR};
  func NetworkRunwayShare alias NRS {g in FAC} :=
    if g in APP then
      sum {n in BIND : g in CAUSERS[n]}
        sum {t in TIER : t <= RISK[g]}
          (t - (if ord(t, TIER) = 1 then 0 else prev(t, TIER)))
            / (max {h in CAUSERS[n]} RISK[h])
            / count {h in CAUSERS[n] : RISK[h] >= t}
    else 0;
  func NetworkShare alias NS {g in FAC} := NRS[g] / count {n in BIND};     -- 7.2

  -- 7: the two components
  func NetworkComponent alias NCOMP :=
    if LNR > LFR then (LNR - LFR) / LNR else 0;
  func Share {g in FAC} :=                                                   -- 7.3
    (1 - NCOMP) * FS[g] + (if NCOMP > 0 then NCOMP * NS[g] else 0);
  func Charge {g in FAC} [AUD] := Share[g] * ReserveCost;

  require {g in FAC} : MC[g] >= 0;
  require : sum {g in FAC} DC[g] > 0;
  require {n in BIND} : count {g in CAUSERS[n] : RISK[g] > THR} > 0;

  check : sum {g in FAC} Share[g] = 1;
  check : sum {g in FAC} Charge[g] = ReserveCost;
