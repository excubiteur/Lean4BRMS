import ReserveResponsibilityShares
open ReserveResponsibilityShares

def Usage := "usage: CalculateShares <Data.csv> [Why <Unit> | WhatIf <Unit> <Megawatts> | Invoice <SingaporeDollars>]"

def main (Arguments : List String) : IO UInt32 := do
  let Path :: Query := Arguments | do IO.eprintln Usage; return 2
  let Interval ← LoadInterval Path
  unless decide (WellPosed Interval) do
    IO.eprintln "interval is not well posed: need SPF ≥ 0, SPF > 0 for the largest PCU, TRQ > 0"
    return 1
  match Query with
  | [] => IO.println (Report Interval)
  | ["Why", Name] => IO.println (Why Interval Name)
  | ["WhatIf", Name, Megawatts] =>
    unless Interval.any (·.Name == Name) do IO.eprintln s!"no unit '{Name}'"; return 1
    let Value ← IO.ofExcept ((ParseDecimal Megawatts).mapError IO.userError)
    IO.println (WhatIf Interval Name (Value * MW))
  | ["Invoice", Dollars] =>
    let Value ← IO.ofExcept ((ParseDecimal Dollars).mapError IO.userError)
    IO.println (Invoice Interval (Value * SGD))
  | _ => IO.eprintln Usage; return 2
  return 0
