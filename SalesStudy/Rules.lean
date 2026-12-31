import Lean4BRMS.RuleLanguage

/-! A study of sales across countries. Every product has its own unit and every
country its own currency and price list. All names and figures are invented. -/
open Lean4BRMS

rules Sales where
  set Countries alias COUNTRY;
  set Products alias SKU;
  unit cur {COUNTRY};
  unit uom {SKU};

  param ListPrice {k in COUNTRY, s in SKU} [cur[k] / uom[s]];
  param Ordered {k in COUNTRY, s in SKU} [uom[s]];
  param ExchangeRate {k in COUNTRY} [SGD / cur[k]];

  func LineValue {k in COUNTRY, s in SKU} [cur[k]] := ListPrice[k, s] * Ordered[k, s];
  func InvoiceTotal {k in COUNTRY} [cur[k]] := sum {s in SKU} LineValue[k, s];
  func Revenue [SGD] := sum {k in COUNTRY} ExchangeRate[k] * InvoiceTotal[k];

  require {k in COUNTRY} : ExchangeRate[k] > 0;
