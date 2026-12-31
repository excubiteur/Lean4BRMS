import WesternAustraliaStudy.Rules
import Lean4BRMS.Text

/-! The draft's worked example, further invented scenarios and generated tests. -/
open Lean4BRMS

namespace WesternAustraliaExample

/-- Consumption is given here in MW and converted back to MWh with the draft's
factor of 6. `Unmetered` is the aggregate of loads without SCADA metering. -/
def Input (Loads : List (String × Rat)) (Contingencies : List (String × Rat × List String))
    (Unmetered : List String := ["Unmetered"]) : Appendix2EStudy.Data where
  Facilities := Loads.map (⟨·.1⟩)
  UnmeteredLoads := Unmetered.map (⟨·⟩)
  NetworkContingencies := Contingencies.map (⟨·.1⟩)
  CauserFacilities Line :=
    (((Contingencies.find? (·.1 == Line.Name)).map (·.2.2)).getD []).map (⟨·⟩)
  MeteredConsumption Load := ⟨((Loads.find? (·.1 == Load.Name)).map (·.2)).getD 0 / 6⟩
  NetworkRisk Line := ⟨((Contingencies.find? (·.1 == Line.Name)).map (·.2.1)).getD 0⟩
  ReserveCost := (10000 : Rat) * AUD

def Show (Data : Appendix2EStudy.Data) : String :=
  "\n".intercalate <| Data.Facilities.map fun Name =>
    s!"{Name}\t{FormatPercentage (Appendix2EStudy.Share Data Name)}\t\
      {FormatQuantity (Appendix2EStudy.Charge Data Name) 2}"

/-- The draft's example: facilities of 250 and 180 MW, other loads of 1,800 MW. -/
def Worked := Input [("A", 250), ("B", 180), ("Unmetered", 1800)] []

/-- The same loads, with a network contingency larger than either. -/
def Networked := Input [("A", 250), ("B", 180), ("Unmetered", 1800)]
  [("Line", 430, ["A", "B"])]

/-- Two tied contingencies. -/
def Tied := Input [("A", 250), ("B", 180), ("C", 250), ("D", 180), ("Unmetered", 1800)]
  [("North", 430, ["A", "B"]), ("South", 430, ["C", "D"])]

#eval IO.println (Show Worked)
#eval IO.println (Show Networked)
#eval IO.println (Show Tied)

def Valid (Data : Appendix2EStudy.Data) : Bool :=
  Appendix2EStudy.Requirements Data && Appendix2EStudy.Checks Data

#guard Valid Worked && Valid Networked && Valid Tied

-- The worked example, exactly: runway 40 % and 12 %, the remaining 48 % by
-- consumption capped at 120 MW.
#guard Appendix2EStudy.FacilityRunwayShare Worked ⟨"A"⟩ = ⟨2/5⟩
#guard Appendix2EStudy.FacilityRunwayShare Worked ⟨"B"⟩ = ⟨3/25⟩
#guard Appendix2EStudy.Share Worked ⟨"A"⟩ = ⟨2/5 + 12/25 * (120/2040)⟩
#guard Appendix2EStudy.Share Worked ⟨"B"⟩ = ⟨3/25 + 12/25 * (120/2040)⟩
#guard Appendix2EStudy.Share Worked ⟨"Unmetered"⟩ = ⟨12/25 * (1800/2040)⟩

/-- Deterministic pseudo-random intervals with two network contingencies. -/
def Generated (Seed : Nat) : Appendix2EStudy.Data :=
  let Draw (Index Salt Range : Nat) :=
    (((Seed * 7919 + Index * 104729 + Salt * 1299709) * 2654435761) % 4294967296 / 65536) % Range
  let Loads := (List.range (1 + Draw 0 0 8)).map fun Index =>
    (s!"Load{Index}", ((20 * (1 + Draw Index 1 20) : Nat) : Rat))
  let First := (Loads.zipIdx.filter fun (_, Index) => Draw Index 2 2 == 0).map (·.1.1)
  let Second := (Loads.zipIdx.filter fun (_, Index) => Draw Index 3 2 == 0).map (·.1.1)
  let Risk : Rat := (100 * (1 + Draw 0 4 9) : Nat)
  Input (("Unmetered", 1800) :: Loads)
    [("First", Risk, First), ("Second", if Draw 0 5 2 == 0 then Risk else Risk / 2, Second)]

def Trials : List Appendix2EStudy.Data :=
  ((List.range 500).map Generated).filter Appendix2EStudy.Requirements

-- trials, and those with a network component
#eval (Trials.length, (Trials.filter fun Data =>
  decide (0 < (Appendix2EStudy.NetworkComponent Data).Value)).length)
#guard Trials.all Appendix2EStudy.Checks

end WesternAustraliaExample
