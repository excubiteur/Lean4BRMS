import ReserveResponsibilityShares.Model

namespace ReserveResponsibilityShares

/-- An unsigned decimal such as `187.5` or `0.002`, read exactly. -/
def ParseDecimal (Text : String) : Except String Rat :=
  let Bad := Except.error s!"bad number '{Text}'"
  match Text.splitOn "." with
  | [Whole] => match Whole.toNat? with
    | some Number => .ok Number
    | none => Bad
  | [Whole, Fraction] => match Whole.toNat?, Fraction.toNat? with
    | some _, some _ =>
      .ok (((Whole ++ Fraction).toNat?.getD 0 : Rat) / (10 ^ Fraction.length : Nat))
    | _, _ => Bad
  | _ => Bad

/-- A header line, then `Name,ScheduledMegawatts,StandingProbabilityOfFailure,
IsSecondaryContingencyUnit`. -/
def ParseInterval (Text : String) : Except String MarketInterval := do
  let Lines := ((Text.splitOn "\n").map (·.trimAscii.toString)).filter
    fun Line => !Line.isEmpty && !Line.startsWith "#"
  let Units ← (Lines.drop 1).mapM fun Line => do
    match (Line.splitOn ",").map (·.trimAscii.toString) with
    | [Name, Megawatts, Probability, Secondary] =>
      unless Secondary == "yes" || Secondary == "no" do
        throw s!"{Name}: IsSecondaryContingencyUnit must be yes or no"
      pure ({ Name, Size := SizeFromSchedule ((← ParseDecimal Megawatts) * MW),
              StandingProbabilityOfFailure := ⟨← ParseDecimal Probability⟩,
              IsSecondaryContingencyUnit := Secondary == "yes" } : GRF)
    | _ => throw s!"expected 4 fields: {Line}"
  let Names := Units.map (·.Name)
  unless Names.eraseDups.length == Names.length do throw "duplicate unit name"
  return Units

def LoadInterval (Path : System.FilePath) : IO MarketInterval := do
  IO.ofExcept ((ParseInterval (← IO.FS.readFile Path)).mapError IO.userError)

end ReserveResponsibilityShares
