import ReserveResponsibilityShares.Rules
import Lean4BRMS.Text

namespace ReserveResponsibilityShares
open Lean4BRMS

/-- One unit of a settlement interval, as read in. -/
structure Unit where
  Name : String
  ScheduledPower : Quantity Power
  StandingProbabilityOfFailure : Quantity Dimensionless
  IsSecondary : Bool := false

abbrev UnitId := Appendix7A.GenerationRegisteredFacilities

/-- The inputs of the rules, from a list of units. -/
def IntervalOf (Units : List Unit) (ReserveCost : Quantity SingaporeMoney := 0) :
    Appendix7A.Data where
  GenerationRegisteredFacilities := Units.map (⟨·.Name⟩)
  SecondaryContingencyUnits := (Units.filter (·.IsSecondary)).map (⟨·.Name⟩)
  ScheduledPower Id := ((Units.find? (·.Name == Id.Name)).map (·.ScheduledPower)).getD 0
  StandingProbabilityOfFailure Id :=
    ((Units.find? (·.Name == Id.Name)).map (·.StandingProbabilityOfFailure)).getD 0
  ReserveCost := ReserveCost

/-- A header line, then `Name,ScheduledMegawatts,StandingProbabilityOfFailure,
IsSecondaryContingencyUnit`. -/
def ParseInterval (Text : String) : Except String Appendix7A.Data := do
  let Lines := ((Text.splitOn "\n").map (·.trimAscii.toString)).filter
    fun Line => !Line.isEmpty && !Line.startsWith "#"
  let Units ← (Lines.drop 1).mapM fun Line => do
    match (Line.splitOn ",").map (·.trimAscii.toString) with
    | [Name, Megawatts, Probability, Secondary] =>
      unless Secondary == "yes" || Secondary == "no" do
        throw s!"{Name}: IsSecondaryContingencyUnit must be yes or no"
      pure ({ Name, ScheduledPower := (← ParseDecimal Megawatts) * MW,
              StandingProbabilityOfFailure := ⟨← ParseDecimal Probability⟩,
              IsSecondary := Secondary == "yes" } : Unit)
    | _ => throw s!"expected 4 fields: {Line}"
  let Names := Units.map (·.Name)
  unless Names.eraseDups.length == Names.length do throw "duplicate unit name"
  return IntervalOf Units

def LoadInterval (Path : System.FilePath) : IO Appendix7A.Data := do
  IO.ofExcept ((ParseInterval (← IO.FS.readFile Path)).mapError IO.userError)

end ReserveResponsibilityShares
