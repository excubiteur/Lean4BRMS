import Lean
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

private partial def UnitDimension (Unit : TSyntax `ruleUnit) : MacroM Term := do
  match Unit with
  | `(ruleUnit| $L / $R) => `(Dimension.Divide $(← UnitDimension L) $(← UnitDimension R))
  | `(ruleUnit| $L * $R) => `(Dimension.Multiply $(← UnitDimension L) $(← UnitDimension R))
  | `(ruleUnit| $Family:ident[$Key:ident]) =>
    `(Dimension.Member $(quote Family.getId.toString) $Key)
  | _ => match Unit.raw[0].getAtomVal with
    | "MW" => `(Power)
    | "h" => `(Time)
    | "MWh" => `(Energy)
    | "SGD" => `(SingaporeMoney)
    | "USD" => `(UnitedStatesMoney)
    | "AUD" => `(AustralianMoney)
    | _ => Macro.throwErrorAt Unit "unknown unit"

private def DimensionOf : Option (TSyntax `ruleUnit) → MacroM Term
  | none => `(Dimensionless)
  | some Unit => do `(canonUnit% $(← UnitDimension Unit))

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

/-! Units cannot tell index positions apart when the unit ignores an index
(`Ordered[k, s]` is in `uom[s]` for every `k`), so index sets are checked
separately. A subset or derived set counts as the set it was taken from. -/
private structure Sets where
  /-- Set name or alias to the set its members come from. -/
  Root : NameMap Name := {}
  /-- Parameter or unit family to the sets of its indices. -/
  Signature : NameMap (Array Name) := {}

private def Sets.Of (Known : Sets) (Set : Syntax) : Name :=
  (Known.Root.find? Set.getId).getD Set.getId

/-- The set an index expression belongs to, where that can be told. -/
private partial def SetOfIndex (Known : Sets) (Scope : NameMap Name) (Index : TSyntax `ruleExpr) :
    Option Name :=
  match Index with
  | `(ruleExpr| $Name:ident) => Scope.find? Name.getId
  | `(ruleExpr| ($Inner)) => SetOfIndex Known Scope Inner
  | `(ruleExpr| first($S:ident)) => some (Known.Of S)
  | `(ruleExpr| last($S:ident)) => some (Known.Of S)
  | `(ruleExpr| next($_:ident, $S:ident)) => some (Known.Of S)
  | `(ruleExpr| prev($_:ident, $S:ident)) => some (Known.Of S)
  | _ => none

/-- Every `name[index, ...]`, with the variables bound around it. -/
private partial def CheckIndices (Known : Sets) (Scope : NameMap Name) (Source : Syntax) :
    MacroM Unit := do
  let Args := Source.getArgs
  -- collect binders `i in S` among the direct children, including optional groups
  let Flat := Args.foldl (init := #[]) fun All A =>
    if A.isOfKind nullKind then All ++ A.getArgs else All.push A
  let mut Inner := Scope
  for h : Position in [0:Flat.size] do
    if Flat[Position].isAtom && Flat[Position].getAtomVal == "in" && 0 < Position then
      let Variable := Flat[Position - 1]!
      let Domain := Flat[Position + 1]!
      if Variable.isIdent then
        -- a domain is a set name, or a `ruleDomain` node that starts with one
        let SetName := if Domain.isIdent then Domain else Domain[0]
        if SetName.isIdent then
          Inner := Inner.insert Variable.getId (Known.Of SetName)
  if 3 ≤ Args.size && Args[0]!.isIdent && Args[1]!.isAtom && Args[1]!.getAtomVal == "[" then
    if let some Expected := Known.Signature.find? Args[0]!.getId then
      -- `f[i]` has the index at 2; `f[i, j]` has them at 2 and 4
      let Indices := if Args.size == 6 then #[Args[2]!, Args[4]!] else #[Args[2]!]
      for Index in Indices, Set in Expected do
        let Found := if Index.isIdent then Inner.find? Index.getId
          else SetOfIndex Known Inner ⟨Index⟩
        if let some Found := Found then
          unless Found == Set do
            Macro.throwErrorAt Index
              s!"{Args[0]!.getId} is indexed by {Set} here, but this index is from {Found}"
  for A in Args do CheckIndices Known Inner A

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
    let mut Known : Sets := {}
    for Source in Statements do
      let Statement : TSyntax `ruleStatement ← match Source with
        | `(ruleStatement| func $N:ident $[alias $A:ident]? $[[$U]]? := $E ;) =>
          `(ruleStatement| param $N:ident $[alias $A:ident]? $[[$U]]? := $E ;)
        | `(ruleStatement| func $N:ident $[alias $A:ident]? {$I:ident in $S:ident} $[[$U]]? := $E ;) =>
          `(ruleStatement| param $N:ident $[alias $A:ident]? {$I:ident in $S:ident} $[[$U]]? := $E ;)
        | `(ruleStatement| func $N:ident $[alias $_:ident]? $[{$_:ident}]? $[[$_]]? ;) =>
          Macro.throwErrorAt N s!"func {N.getId} has no definition; declare an input with param"
        | _ => pure Source
      CheckIndices Known {} Statement
      match Statement with
      | `(ruleStatement| unit $F:ident {$S:ident} ;) =>
        Known := { Known with Signature := Known.Signature.insert F.getId #[Known.Of S] }
      | `(ruleStatement| param $N:ident {$_:ident in $S:ident $[, $_:ident in $T:ident]?} $[[$_]]? ;) =>
        let Sets := #[Known.Of S] ++ (T.map fun T => #[Known.Of T]).getD #[]
        Known := { Known with Signature := Known.Signature.insert N.getId Sets }
      | `(ruleStatement| func $N:ident {$_:ident in $S:ident, $_:ident in $T:ident} $[[$_]]? := $_ ;) =>
        Known := { Known with Signature := Known.Signature.insert N.getId #[Known.Of S, Known.Of T] }
      | `(ruleStatement| param $N:ident $[alias $A:ident]? {$_:ident in $S:ident} $[[$_]]? := $_ ;) =>
        let Names := #[N.getId] ++ (A.map fun A => #[A.getId]).getD #[]
        for Name in Names do
          Known := { Known with Signature := Known.Signature.insert Name #[Known.Of S] }
      | `(ruleStatement| param $N:ident $[alias $A:ident]? {$S:ident} $[[$_]]? ;) =>
        let Names := #[N.getId] ++ (A.map fun A => #[A.getId]).getD #[]
        for Name in Names do
          Known := { Known with Signature := Known.Signature.insert Name #[Known.Of S] }
      | `(ruleStatement| set $N:ident $[alias $A:ident]? within $P:ident ;) =>
        Known := { Known with Root := Known.Root.insert N.getId (Known.Of P) }
        if let some A := A then
          Known := { Known with Root := Known.Root.insert A.getId (Known.Of P) }
      | `(ruleStatement| set $N:ident $[alias $A:ident]? {$_:ident} within $P:ident ;) =>
        Known := { Known with Root := Known.Root.insert N.getId (Known.Of P) }
        if let some A := A then
          Known := { Known with Root := Known.Root.insert A.getId (Known.Of P) }
      | `(ruleStatement| set $N:ident $[alias $A:ident]? $[ordered%$_]? := {$_:ident in $B:ident $[diff $_:ident]? : $_} $[$_:ruleOrder]? ;) =>
        Known := { Known with Root := Known.Root.insert N.getId (Known.Of B) }
        if let some A := A then
          Known := { Known with Root := Known.Root.insert A.getId (Known.Of B) }
      | `(ruleStatement| set $N:ident alias $A:ident $[ordered%$_]? := $_:ruleSet $[$_:ruleOrder]? ;) =>
        Known := { Known with Root := Known.Root.insert A.getId N.getId }
      | `(ruleStatement| set $N:ident alias $A:ident ;) =>
        Known := { Known with Root := Known.Root.insert A.getId N.getId }
      | _ => pure ()
      -- (name, alias, value if derived, type if input)
      let mut Declared : Option (Ident × Option Ident × Option Term × Option Term) := none
      match Statement with
      | `(ruleStatement| unit $_:ident {$_:ident} ;) => pure ()
      | `(ruleStatement| param $N:ident {$I:ident in $_:ident $[, $J:ident in $_:ident]?} $[[$U]]? ;) =>
        let Of ← DimensionOf U
        let Type_ ← match J with
          | none => `(($I : String) → Quantity $Of)
          | some J => `(($I : String) → ($J : String) → Quantity $Of)
        Declared := some (N, none, none, some Type_)
      | `(ruleStatement| func $N:ident {$I:ident in $S:ident, $J:ident in $T:ident} $[[$U]]? := $E ;) =>
        let Of ← DimensionOf U
        let Value ← `(Over $S (fun $I => Over $T (fun $J => InUnit $Of $(← Expand E) (by first | rfl | decide))))
        Declared := some (N, none, some Value, none)
      | `(ruleStatement| set $N:ident $[alias $A:ident]? ;) =>
        Declared := some (N, A, none, some (← `(List String)))
      | `(ruleStatement| set $N:ident $[alias $A:ident]? within $Parent:ident ;) =>
        let Test ← Wrap Bindings
          (← `(List.all (($Input).$N:ident) fun Member => List.contains $Parent Member))
        Checks ← `($Checks && $Test)
        Declared := some (N, A, none, some (← `(List String)))
      | `(ruleStatement| set $N:ident $[alias $A:ident]? {$Index:ident} within $Parent:ident ;) =>
        let Test ← Wrap Bindings (← `(List.all $Index fun Key =>
          List.all (($Input).$N:ident Key) fun Member => List.contains $Parent Member))
        Checks ← `($Checks && $Test)
        Declared := some (N, A, none, some (← `(String → List String)))
      | `(ruleStatement| set $N:ident $[alias $A:ident]? $[ordered%$O]? := $S:ruleSet $[$Order:ruleOrder]? ;) =>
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
        let Of ← DimensionOf U
        let Type_ ← match Over with
          | none => `(Quantity $Of)
          | some _ => `(String → Quantity $Of)
        Declared := some (N, A, none, some Type_)
      | `(ruleStatement| param $N:ident $[alias $A:ident]? $[[$U]]? := $E ;) =>
        Declared := some (N, A, some (← `(InUnit $(← DimensionOf U) $(← Expand E) (by first | rfl | decide))), none)
      | `(ruleStatement| param $N:ident $[alias $A:ident]? {$I:ident in $S:ident} $[[$U]]? := $E ;) =>
        let Value ← `(Over $S (fun $I => InUnit $(← DimensionOf U) $(← Expand E) (by first | rfl | decide)))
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
    let RequirementName := mkIdent (Block.getId ++ `Requirements)
    let RequirementDefinition ←
      `(command| def $RequirementName ($Input : $DataName) : Bool := $Requirements)
    return mkNullNode (#[Structure.raw] ++ Definitions.map (·.raw)
      ++ #[CheckDefinition.raw, RequirementDefinition.raw])

end Lean4BRMS.RuleLanguage
