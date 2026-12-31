import ReserveResponsibilityShares
open Lean4BRMS ReserveResponsibilityShares

def Usage :=
  "usage: CalculateShares <Data.csv> [Why <Unit> | WhatIf <Unit> <Megawatts> | Invoice <SingaporeDollars>]"

def main (Arguments : List String) : IO UInt32 := do
  let Path :: Query := Arguments | do IO.eprintln Usage; return 2
  let Interval ← LoadInterval Path
  unless Appendix7A.Requirements Interval do
    IO.eprintln "the interval does not meet the rules' requirements: need sizes and SPF ≥ 0, \
      SPF > 0 for the largest PCU, TRQ > 0"
    return 1
  let Number (Text : String) := IO.ofExcept ((ParseDecimal Text).mapError IO.userError)
  match Query with
  | [] => IO.println (Report Interval)
  | ["Why", Name] => IO.println (Why Interval ⟨Name⟩)
  | ["WhatIf", Name, Megawatts] =>
    unless Interval.GenerationRegisteredFacilities.contains ⟨Name⟩ do
      IO.eprintln s!"no unit '{Name}'"; return 1
    IO.println (WhatIf Interval ⟨Name⟩ ((← Number Megawatts) * MW))
  | ["Invoice", Dollars] => IO.println (Invoice Interval ((← Number Dollars) * SGD))
  | _ => IO.eprintln Usage; return 2
  return 0
