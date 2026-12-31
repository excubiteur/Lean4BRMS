# Lean4BRMS

If you come from Lean or type theory: here is a small rule language, built from
macros, whose `rules` blocks expand into ordinary definitions. The theorems are
about those very definitions, not about a model of them. Quantities are exact
rationals in types indexed by their dimension. The indices range from fixed
units, which Lean computes, to units that depend on a member of a run-time set,
which it cannot compute and which are cancelled symbolically.

If you write software for a living: business rules that move money usually
exist twice, once as a document and once as code, and the two drift apart. Here
a rule is written once, in a form that reads much like the document and also
runs. Adding megawatts to dollars, or one product's quantity to another's, stops
the build instead of showing up on an invoice. Some properties, such as charges
adding up to the cost being recovered, are proved for all valid data rather
than tested on samples.

Lean4BRMS is that framework: units of measure and an AMPL-like rule language, in
Lean 4, in `Lean4BRMS/`. Two rule sets use it: `ReserveResponsibilityShares`
(Singapore) and `WesternAustraliaStudy` (a study of a Western Australian draft).
A companion study, `SalesStudy`, takes the units somewhere new: they depend on
the data, so that every product has its own unit and every country its own
currency.

In plain terms, units as dependent types are units created at run time. A new
product in the data brings its own unit with it, and the rules need no change.
Yet the compiler has already checked that they never mix it with the unit of
another product.

## Preamble

Some rules that bind market participants are calculations written as law. They
name quantities, define them in terms of one another and say who pays what.
Money changes hands according to the result, every settlement interval.

Such a rule usually exists twice: as the text that binds, and as the software
that settles. People translate the first into the second, and nothing
mechanical guarantees that the two agree. A silence in the text is filled by
whoever writes the code, and an amendment has to be carried across by hand.

Lean4BRMS asks what happens when the rule is written once, in a language
precise enough to execute and to reason about. The specimen is
[Appendix 7A of the Singapore Electricity Market Rules](https://www.home.emcsg.com/-/media/Market-Administration/Market-Rules/Yr2023-Yr2026/01Jan2026/Clean/Appendix-7A-Calculation-of-Reserve-Responsibility-Shares-1Jan26.pdf?rev=5800e391a03c4e1387b5d9444ffece2a&hash=DE35C847DAD678E652351408BDA2FFC2)
(1 January 2026), which allocates the cost of reserve among generators. It is
small enough to read in one sitting and rich enough to matter: it has sets,
ordering, tiers, running sums, physical units, money, and cases the text does
not cover.

Here the appendix is written in Lean 4. It computes shares and charges exactly,
checks units when it compiles, explains each result, answers what-if questions,
and proves that the shares sum to 1 and the charges recover the reserve cost.

The document first presents the appendix, then shows in detail why
DDD and conventional BRMSs fit it poorly, what a modelling language such as AMPL gets right and what it lacks,
why Lean 4 is a good host, and how formal definitions could enter binding
documents. It closes with what building the model showed, then instructions for
running and querying it.

**Status.** This is a study, not an official text or a settlement system. The
published market rules govern. All example data is invented.

## The appendix

Reserve is held so that the power system survives the loss of generation.
Appendix 7A decides who pays for it, settlement interval by settlement interval.

- The requirement (TRQ) is the size of the largest primary contingency unit
  (PCU) plus the sizes of all secondary contingency units (SCUs), the ones
  expected to trip with it.
- Each SCU pays its size as a fraction of TRQ.
- The PCUs share the rest by a "modified runway" rule. The requirement is cut
  into tiers at successive unit sizes. Each tier is paid for by the units large
  enough to need it, in proportion to their failure probabilities.
- Units of 5 MWh or less that are not SCUs pay no reserve.

The whole rule is a function from a few tables to a vector of shares that sum
to 1.

## Why DDD and a conventional BRMS misfit it

**Domain-driven design** organises a model around entities, value objects,
aggregates and services, with identity and lifecycle. It earns its keep where
behaviour belongs to things that change over time. Here nothing changes and
nothing has behaviour. A unit's share is not a property of the unit: it depends
on the size and failure probability of every other primary unit. Put the
calculation on the unit and it needs the whole fleet; put it in a service and
the domain model is left holding data. Either way one formula is spread over
classes, loops and accumulators, and the reader has to reassemble it.

**A business rules engine** such as Drools is built to match many conditions
against a changing working memory and fire whatever applies. Appendix 7A has
few conditions and much arithmetic over ordered collections. Ordering, tier
differences and running sums become intermediate facts, `accumulate` clauses
and control of firing order. What the appendix states as definitions, the
implementation performs as steps.

Lean4BRMS keeps the aim of a BRMS, rules held apart from application code and
readable as rules, and replaces productions that fire with definitions that can
be evaluated and proved. It is a general framework, so far exercised by three small rule sets.

## The structure of the problem

| In the appendix | Mathematically | In AMPL |
|---|---|---|
| Units, SCUs | a set and a subset | `set`, `within` |
| Size, failure probability | indexed data | `param` |
| PCUs | a comprehension | `set … := {g in …: …}` |
| Tiers | an ordered set | `ordered`, `ord`, `prev` |
| PRQ, TRQ, RTQ, IPW | derived quantities | `param … :=` (`func` here) |
| Shares | a sum over a filtered set | `sum {t in TIER: …}` |
| Preconditions | predicates on data | `check` |

AMPL states all of this declaratively and close to the original. If the tiers
are indexed by distinct unit size, equal sizes need no tie-break:

```ampl
set GRF;
set SCU within GRF;
param CSZ := 5;                      # MWh
param SZ  {GRF} >= 0;                # MWh
param SPF {GRF} >= 0, <= 1;

set PCU := {g in GRF diff SCU: SZ[g] > CSZ};
set TIER ordered by Reals := setof {g in PCU} SZ[g];

param PRQ := if card(TIER) > 0 then last(TIER) else 0;
param TRQ := PRQ + sum {g in SCU} SZ[g];
param RTQ {t in TIER} := t - (if ord(t) = 1 then CSZ else prev(t));
param IPW {t in TIER} := sum {g in PCU: SZ[g] >= t} SPF[g];

param RRS {g in GRF} :=
  if g in SCU then SZ[g] / TRQ
  else if g in PCU then
    PRQ / TRQ * SPF[g] *
      sum {t in TIER: t <= SZ[g]} RTQ[t] / (PRQ - CSZ) / IPW[t]
  else 0;
```

This listing has not been run through AMPL. A transliteration of it gives the
same shares as the Lean code on the example data.

## The rule language

This is Appendix 7A as it appears in `ReserveResponsibilityShares/Rules.lean`.
It is not a listing for illustration: Lean compiles it.

```lean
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
```

A `rules` block expands into ordinary Lean:

- `Appendix7A.Data`, a structure holding the inputs (`set` and `param`
  declarations without `:=`).
- One definition per derived set or parameter, such as
  `Appendix7A.IntervalProbabilityWeight`, so any of them can be asked for.
- `Appendix7A.Requirements`, the conjunction of every `require`: what the data
  must satisfy.
- `Appendix7A.Checks`, the conjunction of every `check` and `within`: what the
  results must satisfy.

Compared with AMPL, it separates `func` from `param`: AMPL uses `param` for both
data and defined quantities. Here `param` still does both, while `func` must
have a definition. It also adds `alias` for the rule's abbreviations and `[unit]` on
declarations and literals. A declaration whose computed unit differs from the
stated one does not compile. Sums compare units after computing them, so two
products of the same unit can be added. `ord` and `prev` name their set
explicitly.

Also available: `max`, `count`, `first`, `last`, `next`, indexed sets
(`set Members {N} within GRF`) and `ordered by [reversed] <parameter>`.

Each declared set has its own member type (`Sales.Countries`,
`Sales.Products`), and subsets and filtered sets share their parent's. Indexing
with a member of the wrong set is an ordinary Lean type error.

Still missing: two-index sets, and bounds such as `>= 0` on declarations.

## One statement of the rule

`Rules.lean` is the only statement of the appendix. The theorems are about the
definitions it generates, and the command line and the questions run on them.
There is no second implementation to keep in step.

```lean
theorem SharesSumToOne (D : Appendix7A.Data) (Valid : Appendix7A.Requirements D = true) :
    Total (D.GenerationRegisteredFacilities.map (Appendix7A.ReserveResponsibilityShare D)) = 1

theorem ChargesRecoverReserveCost (D : Appendix7A.Data) (Valid : Appendix7A.Requirements D = true) :
    Total (D.GenerationRegisteredFacilities.map (Appendix7A.ReserveCharge D)) = D.ReserveCost
```

The proof is one exchange of summation: each tier is paid for by the units that
reach it, in proportion to their weights, so the units together pay exactly the
tier's share.

## A study from Western Australia

`WesternAustraliaStudy` writes out Appendix 2E, Calculation of Contingency
Reserve Lower Share, as drafted in the Cost Allocation Review exposure draft
([CARWG papers, 29 August 2023](https://www.wa.gov.au/system/files/2023-08/carwg_2023_08_29_-_papers.pdf)).

**It is a study. No claim is made about the WEM Rules, current or proposed.**

It reproduces the draft's two-facility worked example exactly. That the shares
sum to 1 is tested on scenarios and generated intervals, not proved.

Choices made in writing it:

| Point | Reading used here |
|---|---|
| 3.2 formula and the worked example | The worked example: the runway starts at the threshold |
| 6.5(c) denominator | `NetworkMW(nc,nnc) × (nnc+1−i)`, as in section 3 |
| 7.3(a) sum for the facility component | All facilities of 5.1, so that shares add to 1 |
| 2.2 conversion of MWh to MW | Factor of 6, as written |

Market participants are not modelled: shares are by facility. Appendices 2A
and 2D are outside the study.

## A companion study: units that depend on the data

A shop sells many products in several countries. Each product is counted in its
own unit, and each country has its own price list in its own currency. The unit
of a price is then not known when the rule is written: it depends on which
product and which country. `SalesStudy/Rules.lean` states this directly:

```lean
  unit cur {COUNTRY};
  unit uom {SKU};

  param ListPrice {k in COUNTRY, s in SKU} [cur[k] / uom[s]];
  param Ordered {k in COUNTRY, s in SKU} [uom[s]];
  param ExchangeRate {k in COUNTRY} [SGD / cur[k]];

  func LineValue {k in COUNTRY, s in SKU} [cur[k]] := ListPrice[k, s] * Ordered[k, s];
  func InvoiceTotal {k in COUNTRY} [cur[k]] := sum {s in SKU} LineValue[k, s];
  func Revenue [SGD] := sum {k in COUNTRY} ExchangeRate[k] * InvoiceTotal[k];
```

This is where dependent types earn their place. The type of `ListPrice k s`
mentions `k` and `s`, so these do not compile:

- multiplying one product's price by another product's quantity, even if both
  products happen to be sold by the piece;
- adding two countries' invoices without an exchange rate;
- declaring revenue in SGD and leaving the rate out.

The products and countries are still ordinary data, loaded at run time. A new
product needs no new declaration. `RevenueIsSumOfConvertedLines` proves that,
before rounding, converting invoice totals and converting line by line give the
same revenue, for every catalogue and price list.

The same structure appears wherever a unit belongs to a row of data: commodity
contracts quoted per barrel or per tonne, ingredients in a recipe, securities
priced in their listing currency.

**How it works.** `uom[s]` is an opaque `Dimension`. Lean cannot evaluate
`(cur[k] / uom[s]) * uom[s]` to `cur[k]`, so `canon%` (in `MemberUnits.lean`)
finds the normal form and proves the two units equal. The kernel checks that
proof, so a mistake in `canon%` stops the build instead of mixing units.

**Open ends.** Quantities with a per-member unit print no unit symbol. A
two-index declaration takes no `alias`. Rounding and price dates are not
modelled.

## What AMPL needs, and what this repo provides

AMPL was designed to state optimisation models. This rule optimises nothing,
and a binding rule asks for more than a solver does.

| Needed | Why | Here |
|---|---|---|
| Units and currency | MW, MWh and SGD must not be confused | In the types. AIMMS also checks units; here they share a type system with the proofs |
| Exact arithmetic | Money has to reconcile | `Rat` throughout |
| Theorems | `check` tests one data set, not the rule | Shares sum to 1; charges recover cost |
| Explanation | A participant asks why it pays | `Why`, tier by tier |
| What-if | A participant asks what would change | `WhatIf`, `Difference`, `Invoice` |
| Stated preconditions | The text can be silent where the maths is not | `require` |
| AMPL-like surface syntax | So that a rules drafter can read it | `rules` blocks |

## Why host it in Lean 4

- **One language** for the rule, its data checks, its proofs and the questions
  put to it, all checked together by one build.
- **Proofs are checked by the build.** An amendment that breaks a theorem you
  rely on does not compile.
- **The syntax is extensible.** The rule language here is a few Lean macros, in
  the manner of [Lean4AMPL](https://github.com/excubiteur/Lean4AMPL), which
  does the same for optimisation models.
- **The type system carries the units.**
- **It compiles** to a native command-line program.

The price: few people read Lean, and proofs take skill to maintain.

## Embedding in binding documents

Today the prose is normative and each implementation is an interpretation of it.
The alternative is a literate rulebook: each clause sits beside its formal
definition, and the document that binds is the one that runs. Lean's
documentation tool, Verso, is a candidate for producing it.

- **Drafting:** gaps surface before publication. The table under "Where the
  appendix is silent" below lists those found here.
- **Amendment:** a rule change is a diff, with its effect computed on past
  intervals and its theorems rechecked.
- **Disputes:** participants, the operator and auditors run the same artefact.
- **Precedence:** the instrument must say which governs when prose and formal
  text disagree. That is a legal decision, to be made explicitly.

There is precedent. [Catala](https://github.com/CatalaLang/catala), from Inria,
is a language for literate programming of legislation; its authors
[report](https://arxiv.org/pdf/2103.03198) expressing the whole French family
benefits computation and finding a bug in the official implementation. Catala
is built around default and exception logic, which matters for clauses of the
"subject to section 10.3.3" kind. This repo does not model those.

## What building it showed

**The appendix was never a domain model.** It is a chain of definitions over two
small tables. Written as definitions it takes a few dozen lines. There is no
object in it waiting to be discovered, and no rule waiting to fire. DDD and
rules engines are sound tools for other shapes of problem.

**The arithmetic was the easy part.** The work, and the value, lay in what the
text leaves unsaid: a largest unit that cannot fail, an interval with no primary
unit, ties, rounding. Charges on 10,000 SGD, rounded to the cent, add up to
9,999.99. A programmer can settle each of these silently. A proof will not go
through until the assumption is written down, and rounding shows as soon as the
numbers are exact.

**Formulation matters more than tooling.** Indexing tiers by distinct unit size
makes the tie problem disappear. No engine or type system finds that for you.

**Proofs cost more than rules.** The appendix takes about 30 lines of rules and
its two theorems about 260 lines of proof.

**The short rules have a long tail.** They stand on a rule language and a unit
system that someone has to maintain, and the compiler's error messages are
written for Lean programmers, not for rules drafters.

**One statement, not two.** The first version proved theorems about a
hand-written model and only tested the rules against it, which recreated the
problem it set out to solve. Proving them about the rules themselves let the
model go.

**The central claim is untested.** The rules look readable. No domain expert has
yet read them, let alone written any. One rule set also does not make a
language: the next should be small, unlike this one and full of exceptions.

## Run

Needs [elan](https://github.com/leanprover/elan); the version is pinned in
`lean-toolchain`.

    lake build
    lake exe CalculateShares Data/Example.csv
    lake exe CalculateShares Data/Example.csv Why CCGT2
    lake exe CalculateShares Data/Example.csv WhatIf CCGT1 340
    lake exe CalculateShares Data/Example.csv Invoice 10000

The data columns are `Name`, `ScheduledMegawatts`,
`StandingProbabilityOfFailure` and `IsSecondaryContingencyUnit` (`yes`/`no`).
A unit's size is half its scheduled megawatts, in MWh. The figures are invented.

## Units of measure

`Quantity Of` is a `Rat` tagged with exponents of MW, h, SGD, USD and AUD.
Multiplication and division compute the unit; addition, subtraction and
comparison require the same one.

| Expression | Unit |
|---|---|
| `DispatchPeriod * ScheduledPower[g]`, ½ h × MW | MW·h |
| `SZ / TRQ`, a share | none |
| `RRS * ReserveCost`, a charge | SGD |
| `Charge / SZ` | SGD/(MW·h) |
| `Cost + 7500 * USD` | does not type check |

SGD and USD are separate dimensions. Converting needs a rate of unit SGD/USD.
A bare number scales a quantity; `0` has every unit. A unit can also belong to a
member of a set, as in `uom[s]`; see the companion study.

`MW`, `MWh`, `SGD` and `USD` alias `Megawatt`, `MegawattHour`,
`SingaporeDollar` and `UnitedStatesDollar`.

## Money

A charge is `RRS × ReserveCost`. The reserve cost of the interval is an input:
Appendix 7A only allocates it. `ChargesRecoverReserveCost` proves that the
charges add up to it exactly, before any rounding to cents.

## Naming

Definitions are spelled out in PascalCase. Formulas use the appendix's
abbreviations, each declared with `alias` next to the name it stands for:

```lean
func ReserveTierShare alias RTS {t in TIER} := RTQ[t] / (PRQ - CSZ);
```

| Alias | Full name | Section |
|---|---|---|
| `GRF` | `GenerationRegisteredFacilities` | A.2 |
| `SZ` | `Size` | A.2.1.1 |
| `CSZ` | `CutOffSize` | A.2.1.3 |
| `SCU` | `SecondaryContingencyUnits` | A.3 |
| `PCU` | `PrimaryContingencyUnits` | A.4.1 |
| `TIER` | `TierSizes` | A.4.2 |
| `PRQ` | `PrimaryReserveRequirement` | A.5.1 |
| `SRQ` | `SecondaryReserveRequirement` | A.5.2 |
| `TRQ` | `TotalReserveRequirement` | A.5.3 |
| `RTQ` | `ReserveTierQuantity` | A.6.2 |
| `RTS` | `ReserveTierShare` | A.6.3 |
| `SPF` | `StandingProbabilityOfFailure` | A.7.2 |
| `IPW` | `IntervalProbabilityWeight` | A.7.3 |
| `RRS` | `ReserveResponsibilityShare` | A.9.2 |

## Interrogate

Open `Interrogate.lean` in VS Code with the Lean 4 extension and put the cursor
on a command.

| Question | Ask |
|---|---|
| Who pays what? | `Report Interval` |
| Why does this unit pay that? | `Why Interval "CCGT2"` |
| What if it were scheduled differently? | `WhatIf Interval "CCGT1" (340 * MW)` |
| How much does each pay? | `Invoice Interval (10000 * SGD)` |
| What if it were not secondary? | `Difference Interval (WithoutSecondary Interval "EMB1")` |
| At what schedule does it reach 25 %? | `SmallestScheduleReaching Interval "CCGT3" ⟨1/4⟩` |

A theorem answers a question about every interval; see "One statement of the
rule" above.

## Layout

| File | Contents |
|---|---|
| `Lean4BRMS/Units.lean` | Quantities and units |
| `Lean4BRMS/Member.lean` | A distinct type for the members of each set |
| `Lean4BRMS/MemberUnits.lean` | Cancelling units that depend on the data |
| `Lean4BRMS/Text.lean` | Exact decimals in and out |
| `Lean4BRMS/RuleLanguage.lean` | The rule language |
| `ReserveResponsibilityShares/Rules.lean` | **Appendix 7A** |
| `ReserveResponsibilityShares/Theorems.lean` | Proofs: shares sum to 1, charges recover cost |
| `ReserveResponsibilityShares/Questions.lean` | Reports, explanations, what-ifs |
| `ReserveResponsibilityShares/Parse.lean` | CSV reader |
| `WesternAustraliaStudy/` | The Appendix 2E study and its tests |
| `SalesStudy/` | Companion study: sales across countries, with a theorem |
| `Interrogate.lean` | Worked questions and build-time checks |
| `Main.lean` | Command line |

## Where the appendix is silent

| Gap | Choice made here |
|---|---|
| Largest PCU has SPF = 0: A.9.1 divides by zero | Excluded by `require` |
| No PCU: PRQ is undefined | PRQ = 0 |
| Equal sizes: the size index is not unique | One tier per distinct size |
| TRQ = 0 | Excluded by `require` |

## Not modelled

- Section 10.3.3 of Chapter 6, which qualifies the definition of size.
- Rounding of charges to cents.
- Regulation charges, mentioned only in the explanatory note.
- How SCUs and failure probabilities are established (A.3.1, A.7.1).
- Aggregation across intervals: one file is one interval.

Check the output against EMC settlement figures before relying on it.

## Theorems worth proving next

1. Shares are never negative.
2. Reordering the input does not change any unit's share.
3. Of two PCUs with the same SPF, the larger never pays less.
4. Raising a PCU's own size never lowers its share.
5. The tier lines of `Why` sum to `RRS`.