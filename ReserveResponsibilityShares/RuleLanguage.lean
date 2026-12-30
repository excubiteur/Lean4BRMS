import Lean
import ReserveResponsibilityShares.Model

/-! An AMPL-like rule language. A `rules` block expands into a `Data` structure
for its inputs, one Lean definition for each derived set or parameter, and
`Checks`. -/
namespace ReserveResponsibilityShares.RuleLanguage
open Lean

/-- The type of the members of a set. -/
abbrev Element {A : Type} (_ : List A) : Type := A

/-- A function indexed by a set. The set fixes the argument's type. -/
def Over {A B : Type} (_ : List A) (Value : A → B) : A → B := Value

def Predecessor {Of : Dimension} (Member : Quantity Of) (Set : List (Quantity Of)) : Quantity Of :=
  (Set[Set.idxOf Member - 1]?).getD 0

def Ordered {Of : Dimension} (Values : List (Quantity Of)) : List (Quantity Of) :=
  (Values.mergeSort fun Left Right => decide (Left ≤ Right)).eraseDups

/-- The unit check of a declaration: the computed unit must be the declared one. -/
def InUnit (Of : Dimension) {Computed : Dimension} (Amount : Quantity Computed)
    (_Same : Computed = Of) : Quantity Of := ⟨Amount.Value⟩

declare_syntax_cat ruleUnit (behavior := symbol)
syntax &"MW" : ruleUnit
syntax &"h" : ruleUnit
syntax &"MWh" : ruleUnit
syntax &"SGD" : ruleUnit
syntax &"USD" : ruleUnit

declare_syntax_cat ruleExpr (behavior := symbol)
syntax num : ruleExpr
syntax num " [" ruleUnit "]" : ruleExpr
syntax scientific " [" ruleUnit "]" : ruleExpr
syntax ident : ruleExpr
syntax:max ident noWs "[" ruleExpr "]" : ruleExpr
syntax "(" ruleExpr ")" : ruleExpr
syntax:70 ruleExpr:70 " * " ruleExpr:71 : ruleExpr
syntax:70 ruleExpr:70 " / " ruleExpr:71 : ruleExpr
syntax:65 ruleExpr:65 " + " ruleExpr:66 : ruleExpr
syntax:65 ruleExpr:65 " - " ruleExpr:66 : ruleExpr
syntax:50 ruleExpr:51 " = " ruleExpr:51 : ruleExpr
syntax:50 ruleExpr:51 " <= " ruleExpr:51 : ruleExpr
syntax:50 ruleExpr:51 " < " ruleExpr:51 : ruleExpr
syntax:50 ruleExpr:51 " >= " ruleExpr:51 : ruleExpr
syntax:50 ruleExpr:51 " > " ruleExpr:51 : ruleExpr
syntax:50 ruleExpr:51 " in " ident : ruleExpr
syntax "if " ruleExpr " then " ruleExpr " else " ruleExpr : ruleExpr
syntax &"sum" " {" ident " in " ident (" : " ruleExpr)? "} " ruleExpr:70 : ruleExpr
syntax &"card" "(" ident ")" : ruleExpr
syntax &"last" "(" ident ")" : ruleExpr
syntax &"ord" "(" ident ", " ident ")" : ruleExpr
syntax &"prev" "(" ident ", " ident ")" : ruleExpr

declare_syntax_cat ruleSet (behavior := symbol)
syntax "{" ident " in " ident (&"diff" ident)? " : " ruleExpr "}" : ruleSet
syntax &"setof" " {" ident " in " ident "} " ruleExpr : ruleSet

declare_syntax_cat ruleStatement (behavior := symbol)
syntax &"set" ident (&"alias" ident)? ";" : ruleStatement
syntax &"set" ident (&"alias" ident)? &"within" ident ";" : ruleStatement
syntax &"set" ident (&"alias" ident)? (&"ordered")? " := " ruleSet ";" : ruleStatement
syntax &"param" ident (&"alias" ident)? (" {" ident "}")? (" [" ruleUnit "]")? ";" : ruleStatement
syntax &"param" ident (&"alias" ident)? (" [" ruleUnit "]")? " := " ruleExpr ";" : ruleStatement
syntax &"param" ident (&"alias" ident)? " {" ident " in " ident "}" (" [" ruleUnit "]")?
  " := " ruleExpr ";" : ruleStatement
syntax &"check" (" {" ident " in " ident "}")? " : " ruleExpr ";" : ruleStatement

private def DimensionOf : Option (TSyntax `ruleUnit) → MacroM Term
  | none => `(Dimensionless)
  | some Unit => match Unit.raw[0].getAtomVal with
    | "MW" => `(Power)
    | "h" => `(Time)
    | "MWh" => `(Energy)
    | "SGD" => `(SingaporeMoney)
    | "USD" => `(UnitedStatesMoney)
    | _ => Macro.throwErrorAt Unit "unknown unit"

private def UnitValue (Unit : TSyntax `ruleUnit) : MacroM Term :=
  match Unit.raw[0].getAtomVal with
    | "MW" => `(Megawatt)
    | "h" => `(Hour)
    | "MWh" => `(MegawattHour)
    | "SGD" => `(SingaporeDollar)
    | "USD" => `(UnitedStatesDollar)
    | _ => Macro.throwErrorAt Unit "unknown unit"

partial def Expand (Source : TSyntax `ruleExpr) : MacroM Term := do
  match Source with
  | `(ruleExpr| $Number:num) => `($Number)
  | `(ruleExpr| $Number:num [$Unit]) => `(($Number : Rat) * $(← UnitValue Unit))
  | `(ruleExpr| $Number:scientific [$Unit]) => `(($Number : Rat) * $(← UnitValue Unit))
  | `(ruleExpr| $Name:ident) => `($Name)
  | `(ruleExpr| $Name:ident[$Index]) => `($Name $(← Expand Index))
  | `(ruleExpr| ($Inner)) => `(($(← Expand Inner)))
  | `(ruleExpr| $L * $R) => `($(← Expand L) * $(← Expand R))
  | `(ruleExpr| $L / $R) => `($(← Expand L) / $(← Expand R))
  | `(ruleExpr| $L + $R) => `($(← Expand L) + $(← Expand R))
  | `(ruleExpr| $L - $R) => `($(← Expand L) - $(← Expand R))
  | `(ruleExpr| $L = $R) => `($(← Expand L) = $(← Expand R))
  | `(ruleExpr| $L <= $R) => `($(← Expand L) ≤ $(← Expand R))
  | `(ruleExpr| $L < $R) => `($(← Expand L) < $(← Expand R))
  | `(ruleExpr| $L >= $R) => `($(← Expand R) ≤ $(← Expand L))
  | `(ruleExpr| $L > $R) => `($(← Expand R) < $(← Expand L))
  | `(ruleExpr| $Member in $Set:ident) => `(List.contains $Set $(← Expand Member) = true)
  | `(ruleExpr| if $C then $T else $F) => do
    let Condition ← Expand C
    let Then ← Expand T
    let Else ← Expand F
    `(if $Condition then $Then else $Else)
  | `(ruleExpr| sum {$I:ident in $Set:ident $[: $Condition]?} $Body) => do
    let Members ← match Condition with
      | none => `($Set)
      | some C => `(List.filter (fun ($I : Element $Set) => decide $(← Expand C)) $Set)
    `(Total (List.map (fun ($I : Element $Set) => $(← Expand Body)) $Members))
  | `(ruleExpr| card($Set:ident)) => `(List.length $Set)
  | `(ruleExpr| last($Set:ident)) => `((List.getLast? $Set).getD 0)
  | `(ruleExpr| ord($Member:ident, $Set:ident)) => `(List.idxOf $Member $Set + 1)
  | `(ruleExpr| prev($Member:ident, $Set:ident)) => `(Predecessor $Member $Set)
  | _ => Macro.throwErrorAt Source "unsupported expression"

private def ExpandSet (Source : TSyntax `ruleSet) (IsOrdered : Bool) : MacroM Term := do
  match Source with
  | `(ruleSet| {$I:ident in $Base:ident $[diff $Without:ident]? : $Condition}) => do
    let Members ← match Without with
      | none => `($Base)
      | some W => `(List.filter (fun Member => !List.contains $W Member) $Base)
    `(List.filter (fun ($I : Element $Base) => decide $(← Expand Condition)) $Members)
  | `(ruleSet| setof {$I:ident in $Base:ident} $Body) => do
    let Values ← `(List.map (fun ($I : Element $Base) => $(← Expand Body)) $Base)
    if IsOrdered then `(Ordered $Values) else `(List.eraseDups $Values)
  | _ => Macro.throwErrorAt Source "unsupported set"

/-- One local binding, to be wrapped around whatever follows it. -/
private structure Binding where
  Name : Ident
  Value : Term

private def Wrap (Bindings : Array Binding) (Body : Term) : MacroM Term :=
  Bindings.foldrM (fun B Rest => `(let $(B.Name) := $(B.Value); $Rest)) Body

syntax (name := RulesBlock) "rules " ident " where " ruleStatement* : command

macro_rules
  | `(rules $Block:ident where $Statements*) => do
    let Input := mkIdent `Input
    let DataName := mkIdent (Block.getId ++ `Data)
    let mut Fields : Array (Ident × Term) := #[]
    let mut Bindings : Array Binding := #[]
    let mut Definitions : Array (TSyntax `command) := #[]
    let mut Checks : Term ← `(true)
    for Statement in Statements do
      -- (name, alias, value if derived, type if input)
      let mut Declared : Option (Ident × Option Ident × Option Term × Option Term) := none
      match Statement with
      | `(ruleStatement| set $N:ident $[alias $A:ident]? ;) =>
        Declared := some (N, A, none, some (← `(List String)))
      | `(ruleStatement| set $N:ident $[alias $A:ident]? within $Parent:ident ;) =>
        let Test ← Wrap Bindings
          (← `(List.all (($Input).$N:ident) fun Member => List.contains $Parent Member))
        Checks ← `($Checks && $Test)
        Declared := some (N, A, none, some (← `(List String)))
      | `(ruleStatement| set $N:ident $[alias $A:ident]? $[ordered%$O]? := $S:ruleSet ;) =>
        Declared := some (N, A, some (← ExpandSet S O.isSome), none)
      | `(ruleStatement| param $N:ident $[alias $A:ident]? $[{$Over:ident}]? $[[$U]]? ;) =>
        let Of ← DimensionOf U
        let Type_ ← match Over with
          | none => `(Quantity $Of)
          | some _ => `(String → Quantity $Of)
        Declared := some (N, A, none, some Type_)
      | `(ruleStatement| param $N:ident $[alias $A:ident]? $[[$U]]? := $E ;) =>
        Declared := some (N, A, some (← `(InUnit $(← DimensionOf U) $(← Expand E) (by decide))), none)
      | `(ruleStatement| param $N:ident $[alias $A:ident]? {$I:ident in $S:ident} $[[$U]]? := $E ;) =>
        let Value ← `(Over $S (fun $I => InUnit $(← DimensionOf U) $(← Expand E) (by decide)))
        Declared := some (N, A, some Value, none)
      | `(ruleStatement| check $[{$I:ident in $S:ident}]? : $E ;) =>
        let Test ← match I, S with
          | some I, some S => `(List.all $S fun ($I : Element $S) => decide $(← Expand E))
          | _, _ => `(decide $(← Expand E))
        let Whole ← Wrap Bindings Test
        Checks ← `($Checks && $Whole)
      | _ => Macro.throwErrorAt Statement "unsupported statement"
      let some (Name, Alias, Value, Type_) := Declared | continue
      match Type_ with
      | some Type_ =>
        Fields := Fields.push (Name, Type_)
        Bindings := Bindings.push ⟨Name, ← `(($Input).$Name:ident)⟩
      | none =>
        let some Value := Value | Macro.throwUnsupported
        Bindings := Bindings.push ⟨Name, Value⟩
        let Full := mkIdentFrom Name (Block.getId ++ Name.getId)
        let Body ← Wrap Bindings (← `($Name))
        Definitions := Definitions.push (← `(command| def $Full ($Input : $DataName) := $Body))
      if let some Alias := Alias then
        Bindings := Bindings.push ⟨Alias, Name⟩
    let Names := Fields.map (·.1)
    let Types := Fields.map (·.2)
    let Structure ← `(command| structure $DataName where $[($Names : $Types)]*)
    let CheckName := mkIdent (Block.getId ++ `Checks)
    let CheckDefinition ← `(command| def $CheckName ($Input : $DataName) : Bool := $Checks)
    return mkNullNode (#[Structure.raw] ++ Definitions.map (·.raw) ++ #[CheckDefinition.raw])

end ReserveResponsibilityShares.RuleLanguage
