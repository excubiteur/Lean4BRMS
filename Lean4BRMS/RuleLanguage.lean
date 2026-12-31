import Lean
import Lean4BRMS.Member
import Lean4BRMS.MemberUnits

/-! An AMPL-like rule language. A `rules` block expands into a `Data` structure
for its inputs, one Lean definition for each derived set or parameter, and
`Checks`. -/
namespace Lean4BRMS.RuleLanguage
open Lean

/-- The type of the members of a set. -/
abbrev Element {A : Type} (_ : List A) : Type := A

/-- A function indexed by a set. The set fixes the argument's type; the
result's type may depend on the member, as its unit can. -/
def Over {A : Type} {B : A → Type} (_ : List A) (Value : (Member : A) → B Member) :
    (Member : A) → B Member := Value

def Predecessor {A : Type} [BEq A] [Inhabited A] (Member : A) (Set : List A) : A :=
  (Set[Set.idxOf Member - 1]?).getD default

def Successor {A : Type} [BEq A] [Inhabited A] (Member : A) (Set : List A) : A :=
  (Set[Set.idxOf Member + 1]?).getD default

/-- Members in order of a key. The sort is stable: ties keep their order. -/
def SortedBy {A : Type} {Of : Dimension} (Key : A → Quantity Of) (Reversed : Bool)
    (Set : List A) : List A :=
  Set.mergeSort fun Left Right =>
    if Reversed then decide (Key Right ≤ Key Left) else decide (Key Left ≤ Key Right)

/-- The largest of some quantities; zero when there are none. -/
def Largest {Of : Dimension} (Values : List (Quantity Of)) : Quantity Of :=
  Values.foldr (fun Value Rest => if Value ≤ Rest then Rest else Value) 0

def Ordered {Of : Dimension} (Values : List (Quantity Of)) : List (Quantity Of) :=
  (Values.mergeSort fun Left Right => decide (Left ≤ Right)).eraseDups

/-- The unit check of a declaration: the computed unit must be the declared one. -/
def InUnit (Of : Dimension) {Computed : Dimension} (Amount : Quantity Computed)
    (_Same : Computed = Of) : Quantity Of := ⟨Amount.Value⟩

/-- Addition and subtraction in rules. Units need only be equal once their
exponents are computed: `a * b + c * d` is fine when both products have one unit. -/
@[reducible] def Plus {Of Other : Dimension} (Left : Quantity Of) (Right : Quantity Other)
    (_Same : Other = Of) : Quantity Of := Left + ⟨Right.Value⟩

@[reducible] def Minus {Of Other : Dimension} (Left : Quantity Of) (Right : Quantity Other)
    (_Same : Other = Of) : Quantity Of := Left - ⟨Right.Value⟩

declare_syntax_cat ruleUnit (behavior := symbol)
syntax &"MW" : ruleUnit
syntax &"h" : ruleUnit
syntax &"MWh" : ruleUnit
syntax &"SGD" : ruleUnit
syntax &"USD" : ruleUnit
syntax &"AUD" : ruleUnit
syntax ident noWs "[" ident "]" : ruleUnit
syntax:70 ruleUnit:70 " / " ruleUnit:71 : ruleUnit
syntax:70 ruleUnit:70 " * " ruleUnit:71 : ruleUnit

declare_syntax_cat ruleExpr (behavior := symbol)

/-- What can be ranged over: a set, or one member of an indexed set. -/
declare_syntax_cat ruleDomain
syntax ident : ruleDomain
syntax ident noWs "[" ruleExpr "]" : ruleDomain
syntax num : ruleExpr
syntax num " [" ruleUnit "]" : ruleExpr
syntax scientific " [" ruleUnit "]" : ruleExpr
syntax ident : ruleExpr
syntax:max ident noWs "[" ruleExpr "]" : ruleExpr
syntax:max ident noWs "[" ruleExpr ", " ruleExpr "]" : ruleExpr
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
syntax:50 ruleExpr:51 " in " ruleDomain : ruleExpr
syntax "if " ruleExpr " then " ruleExpr " else " ruleExpr : ruleExpr
syntax &"sum" " {" ident " in " ruleDomain (" : " ruleExpr)? "} " ruleExpr:70 : ruleExpr
syntax &"max" " {" ident " in " ruleDomain (" : " ruleExpr)? "} " ruleExpr:70 : ruleExpr
syntax &"count" " {" ident " in " ruleDomain (" : " ruleExpr)? "}" : ruleExpr
syntax &"card" "(" ident ")" : ruleExpr
syntax &"first" "(" ident ")" : ruleExpr
syntax &"last" "(" ident ")" : ruleExpr
syntax &"next" "(" ident ", " ident ")" : ruleExpr
syntax &"ord" "(" ident ", " ident ")" : ruleExpr
syntax &"prev" "(" ident ", " ident ")" : ruleExpr

declare_syntax_cat ruleSet (behavior := symbol)
syntax "{" ident " in " ident (&"diff" ident)? " : " ruleExpr "}" : ruleSet
syntax &"setof" " {" ident " in " ident "} " ruleExpr : ruleSet

declare_syntax_cat ruleOrder (behavior := symbol)
syntax &"ordered" &"by" (&"reversed")? ident : ruleOrder

declare_syntax_cat ruleStatement (behavior := symbol)
syntax &"unit" ident " {" ident "}" ";" : ruleStatement
syntax &"param" ident " {" ident " in " ident (", " ident " in " ident)? "}" (" [" ruleUnit "]")? ";" : ruleStatement
syntax &"func" ident " {" ident " in " ident ", " ident " in " ident "}" (" [" ruleUnit "]")?
  " := " ruleExpr ";" : ruleStatement
syntax &"set" ident (&"alias" ident)? ";" : ruleStatement
syntax &"set" ident (&"alias" ident)? &"within" ident ";" : ruleStatement
syntax &"set" ident (&"alias" ident)? " {" ident "}" &"within" ident ";" : ruleStatement
syntax &"set" ident (&"alias" ident)? (&"ordered")? " := " ruleSet (ruleOrder)? ";" : ruleStatement
syntax &"require" (" {" ident " in " ident "}")? " : " ruleExpr ";" : ruleStatement
syntax &"param" ident (&"alias" ident)? (" {" ident "}")? (" [" ruleUnit "]")? ";" : ruleStatement
syntax &"param" ident (&"alias" ident)? (" [" ruleUnit "]")? " := " ruleExpr ";" : ruleStatement
syntax &"param" ident (&"alias" ident)? " {" ident " in " ident "}" (" [" ruleUnit "]")?
  " := " ruleExpr ";" : ruleStatement
-- `func` is for defined quantities only; `param` declares inputs and may also define.
syntax &"func" ident (&"alias" ident)? (" [" ruleUnit "]")? " := " ruleExpr ";" : ruleStatement
syntax &"func" ident (&"alias" ident)? " {" ident " in " ident "}" (" [" ruleUnit "]")?
  " := " ruleExpr ";" : ruleStatement
syntax &"func" ident (&"alias" ident)? (" {" ident "}")? (" [" ruleUnit "]")? ";" : ruleStatement
syntax &"check" (" {" ident " in " ident "}")? " : " ruleExpr ";" : ruleStatement

private partial def UnitDimension (Families : NameMap Term) (Unit : TSyntax `ruleUnit) :
    MacroM Term := do
  match Unit with
  | `(ruleUnit| $L / $R) => `(Dimension.Divide $(← UnitDimension Families L) $(← UnitDimension Families R))
  | `(ruleUnit| $L * $R) => `(Dimension.Multiply $(← UnitDimension Families L) $(← UnitDimension Families R))
  | `(ruleUnit| $Family:ident[$Key:ident]) =>
    let some Type_ := Families.find? Family.getId
      | Macro.throwErrorAt Family "undeclared unit family"
    `(Dimension.Member $(quote Family.getId.toString) (($Key : $Type_)).Name)
  | _ => match Unit.raw[0].getAtomVal with
    | "MW" => `(Power)
    | "h" => `(Time)
    | "MWh" => `(Energy)
    | "SGD" => `(SingaporeMoney)
    | "USD" => `(UnitedStatesMoney)
    | "AUD" => `(AustralianMoney)
    | _ => Macro.throwErrorAt Unit "unknown unit"

private def DimensionOf (Families : NameMap Term) :
    Option (TSyntax `ruleUnit) → MacroM Term
  | none => `(Dimensionless)
  | some Unit => do `(canonUnit% $(← UnitDimension Families Unit))

private def UnitValue (Unit : TSyntax `ruleUnit) : MacroM Term :=
  match Unit.raw[0].getAtomVal with
    | "MW" => `(Megawatt)
    | "h" => `(Hour)
    | "MWh" => `(MegawattHour)
    | "SGD" => `(SingaporeDollar)
    | "USD" => `(UnitedStatesDollar)
    | "AUD" => `(AustralianDollar)
    | _ => Macro.throwErrorAt Unit "a literal needs a single fixed unit"

mutual
partial def Expand (Source : TSyntax `ruleExpr) : MacroM Term := do
  match Source with
  | `(ruleExpr| $Number:num) => `($Number)
  | `(ruleExpr| $Number:num [$Unit]) => `(($Number : Rat) * $(← UnitValue Unit))
  | `(ruleExpr| $Number:scientific [$Unit]) => `(($Number : Rat) * $(← UnitValue Unit))
  | `(ruleExpr| $Name:ident) => `($Name)
  | `(ruleExpr| $Name:ident[$Index]) => `($Name $(← Expand Index))
  | `(ruleExpr| $Name:ident[$First, $Second]) => `($Name $(← Expand First) $(← Expand Second))
  | `(ruleExpr| ($Inner)) => `(($(← Expand Inner)))
  | `(ruleExpr| $L * $R) => `(canon% ($(← Expand L) * $(← Expand R)))
  | `(ruleExpr| $L / $R) => `(canon% ($(← Expand L) / $(← Expand R)))
  | `(ruleExpr| $L + $R) => `(Plus $(← Expand L) $(← Expand R) (by rfl))
  | `(ruleExpr| $L - $R) => `(Minus $(← Expand L) $(← Expand R) (by rfl))
  | `(ruleExpr| $L = $R) => `($(← Expand L) = $(← Expand R))
  | `(ruleExpr| $L <= $R) => `($(← Expand L) ≤ $(← Expand R))
  | `(ruleExpr| $L < $R) => `($(← Expand L) < $(← Expand R))
  | `(ruleExpr| $L >= $R) => `($(← Expand R) ≤ $(← Expand L))
  | `(ruleExpr| $L > $R) => `($(← Expand R) < $(← Expand L))
  | `(ruleExpr| $Member in $Set:ruleDomain) => do
    let Members ← ExpandDomain Set
    `(List.contains $Members $(← Expand Member) = true)
  | `(ruleExpr| if $C then $T else $F) => do
    let Condition ← Expand C
    let Then ← Expand T
    let Else ← Expand F
    `(if $Condition then $Then else $Else)
  | `(ruleExpr| sum {$I:ident in $Set:ruleDomain $[: $Condition]?} $Body) => do
    let (Members, Value) ← ExpandRange I Set Condition Body
    `(Total (List.map $Value $Members))
  | `(ruleExpr| max {$I:ident in $Set:ruleDomain $[: $Condition]?} $Body) => do
    let (Members, Value) ← ExpandRange I Set Condition Body
    `(Largest (List.map $Value $Members))
  | `(ruleExpr| count {$I:ident in $Set:ruleDomain $[: $Condition]?}) => do
    let Members ← ExpandMembers I Set Condition
    `((⟨(List.length $Members : Rat)⟩ : Quantity Dimensionless))
  | `(ruleExpr| card($Set:ident)) => `(List.length $Set)
  | `(ruleExpr| first($Set:ident)) => `((List.head? $Set).getD default)
  | `(ruleExpr| last($Set:ident)) => `((List.getLast? $Set).getD default)
  | `(ruleExpr| next($Member:ident, $Set:ident)) => `(Successor $Member $Set)
  | `(ruleExpr| ord($Member:ident, $Set:ident)) => `(List.idxOf $Member $Set + 1)
  | `(ruleExpr| prev($Member:ident, $Set:ident)) => `(Predecessor $Member $Set)
  | _ => Macro.throwErrorAt Source "unsupported expression"

partial def ExpandDomain (Source : TSyntax `ruleDomain) : MacroM Term := do
  match Source with
  | `(ruleDomain| $Name:ident) => `($Name)
  | `(ruleDomain| $Name:ident[$Index]) => `($Name $(← Expand Index))
  | _ => Macro.throwErrorAt Source "unsupported domain"

partial def ExpandMembers (I : Ident) (Set : TSyntax `ruleDomain)
    (Condition : Option (TSyntax `ruleExpr)) : MacroM Term := do
  let Domain ← ExpandDomain Set
  match Condition with
  | none => return Domain
  | some C => `(List.filter (fun ($I : Element $Domain) => decide $(← Expand C)) $Domain)

partial def ExpandRange (I : Ident) (Set : TSyntax `ruleDomain)
    (Condition : Option (TSyntax `ruleExpr)) (Body : TSyntax `ruleExpr) :
    MacroM (Term × Term) := do
  let Domain ← ExpandDomain Set
  let Members ← ExpandMembers I Set Condition
  let Value ← `(fun ($I : Element $Domain) => canon% $(← Expand Body))
  return (Members, Value)
end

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
    let mut Requirements : Term ← `(true)
    -- which member type a set, alias or unit family ranges over
    let mut Types : NameMap Term := {}
    let mut Families : NameMap Term := {}
    let mut TypeNames : Array (TSyntax `command) := #[]
    for Source in Statements do
      let Statement : TSyntax `ruleStatement ← match Source with
        | `(ruleStatement| func $N:ident $[alias $A:ident]? $[[$U]]? := $E ;) =>
          `(ruleStatement| param $N:ident $[alias $A:ident]? $[[$U]]? := $E ;)
        | `(ruleStatement| func $N:ident $[alias $A:ident]? {$I:ident in $S:ident} $[[$U]]? := $E ;) =>
          `(ruleStatement| param $N:ident $[alias $A:ident]? {$I:ident in $S:ident} $[[$U]]? := $E ;)
        | `(ruleStatement| func $N:ident $[alias $_:ident]? $[{$_:ident}]? $[[$_]]? ;) =>
          Macro.throwErrorAt N s!"func {N.getId} has no definition; declare an input with param"
        | _ => pure Source
      -- (name, alias, value if derived, type if input)
      let mut Declared : Option (Ident × Option Ident × Option Term × Option Term) := none
      match Statement with
      | `(ruleStatement| unit $F:ident {$S:ident} ;) =>
        let some Type_ := Types.find? S.getId | Macro.throwErrorAt S "undeclared set"
        Families := Families.insert F.getId Type_
      | `(ruleStatement| param $N:ident {$I:ident in $S:ident $[, $J:ident in $T:ident]?} $[[$U]]? ;) =>
        let Of ← DimensionOf Families U
        let some First := Types.find? S.getId | Macro.throwErrorAt S "undeclared set"
        let Type_ ← match J, T with
          | some J, some T => do
            let some Second := Types.find? T.getId | Macro.throwErrorAt T "undeclared set"
            `(($I : $First) → ($J : $Second) → Quantity $Of)
          | _, _ => `(($I : $First) → Quantity $Of)
        Declared := some (N, none, none, some Type_)
      | `(ruleStatement| func $N:ident {$I:ident in $S:ident, $J:ident in $T:ident} $[[$U]]? := $E ;) =>
        let Of ← DimensionOf Families U
        let Value ← `(Over $S (fun $I => Over $T (fun $J => InUnit $Of $(← Expand E) (by first | rfl | decide))))
        Declared := some (N, none, some Value, none)
      | `(ruleStatement| set $N:ident $[alias $A:ident]? ;) =>
        -- a new set: it gets a member type of its own
        let TypeName := mkIdentFrom N (Block.getId ++ N.getId)
        TypeNames := TypeNames.push (← `(command|
          abbrev $TypeName : Type := Member $(quote (Block.getId ++ N.getId).toString)))
        Types := Types.insert N.getId TypeName
        if let some A := A then Types := Types.insert A.getId TypeName
        Declared := some (N, A, none, some (← `(List $TypeName)))
      | `(ruleStatement| set $N:ident $[alias $A:ident]? within $Parent:ident ;) =>
        let some Type_ := Types.find? Parent.getId | Macro.throwErrorAt Parent "undeclared set"
        Types := Types.insert N.getId Type_
        if let some A := A then Types := Types.insert A.getId Type_
        let Test ← Wrap Bindings
          (← `(List.all (($Input).$N:ident) fun Member => List.contains $Parent Member))
        Checks ← `($Checks && $Test)
        Declared := some (N, A, none, some (← `(List $Type_)))
      | `(ruleStatement| set $N:ident $[alias $A:ident]? {$Index:ident} within $Parent:ident ;) =>
        let some Key := Types.find? Index.getId | Macro.throwErrorAt Index "undeclared set"
        let some Type_ := Types.find? Parent.getId | Macro.throwErrorAt Parent "undeclared set"
        -- not a set itself: each `N[k]` ranges over the parent's members
        let Test ← Wrap Bindings (← `(List.all $Index fun Key =>
          List.all (($Input).$N:ident Key) fun Member => List.contains $Parent Member))
        Checks ← `($Checks && $Test)
        Declared := some (N, A, none, some (← `($Key → List $Type_)))
      | `(ruleStatement| set $N:ident $[alias $A:ident]? $[ordered%$O]? := $S:ruleSet $[$Order:ruleOrder]? ;) =>
        -- a filtered set has the members of the set it came from
        if let `(ruleSet| {$_:ident in $Base:ident $[diff $_:ident]? : $_}) := S then
          if let some Type_ := Types.find? Base.getId then
            Types := Types.insert N.getId Type_
            if let some A := A then Types := Types.insert A.getId Type_
        let mut Set ← ExpandSet S O.isSome
        if let some Order := Order then
          match Order with
          | `(ruleOrder| ordered by $[reversed%$R]? $Key:ident) =>
            let Reversed ← if R.isSome then `(true) else `(false)
            Set ← `(SortedBy $Key $Reversed $Set)
          | _ => Macro.throwErrorAt Order "unsupported order"
        Declared := some (N, A, some Set, none)
      | `(ruleStatement| require $[{$I:ident in $S:ident}]? : $E ;) =>
        let Test ← match I, S with
          | some I, some S => `(List.all $S fun ($I : Element $S) => decide $(← Expand E))
          | _, _ => `(decide $(← Expand E))
        let Whole ← Wrap Bindings Test
        Requirements ← `($Requirements && $Whole)
      | `(ruleStatement| param $N:ident $[alias $A:ident]? $[{$Over:ident}]? $[[$U]]? ;) =>
        let Of ← DimensionOf Families U
        let Type_ ← match Over with
          | none => `(Quantity $Of)
          | some Over => do
            let some Key := Types.find? Over.getId | Macro.throwErrorAt Over "undeclared set"
            `($Key → Quantity $Of)
        Declared := some (N, A, none, some Type_)
      | `(ruleStatement| param $N:ident $[alias $A:ident]? $[[$U]]? := $E ;) =>
        Declared := some (N, A, some (← `(InUnit $(← DimensionOf Families U) $(← Expand E) (by first | rfl | decide))), none)
      | `(ruleStatement| param $N:ident $[alias $A:ident]? {$I:ident in $S:ident} $[[$U]]? := $E ;) =>
        let Value ← `(Over $S (fun $I => InUnit $(← DimensionOf Families U) $(← Expand E) (by first | rfl | decide)))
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
    let FieldTypes := Fields.map (·.2)
    let Structure ← `(command| structure $DataName where $[($Names : $FieldTypes)]*)
    let CheckName := mkIdent (Block.getId ++ `Checks)
    let CheckDefinition ← `(command| def $CheckName ($Input : $DataName) : Bool := $Checks)
    let RequirementName := mkIdent (Block.getId ++ `Requirements)
    let RequirementDefinition ←
      `(command| def $RequirementName ($Input : $DataName) : Bool := $Requirements)
    return mkNullNode (TypeNames.map (·.raw) ++ #[Structure.raw] ++ Definitions.map (·.raw)
      ++ #[CheckDefinition.raw, RequirementDefinition.raw])

end Lean4BRMS.RuleLanguage
