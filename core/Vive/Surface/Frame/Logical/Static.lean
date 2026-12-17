-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Static.Elements
import Vive.Analysis.ResultOrder

/-! Static directives select a contiguous indented body before
    ordinary layout. An enabled condition translates its children's
    columns into the containing scope. A family substitutes each
    row and reads each nested selector in the enclosing scope. -/
namespace Vive.Surface.Frame.Logical
namespace Static

inductive Directive
  | condition (test : Option Bool)
  | family (selection : Family)

/-- A value named `static` may precede the `else` of an expression. -/
def alternative (tokens : Array Token) (i : Nat) :=
  tokens[i+1]!.text == "else" && tokens[i+1]!.line == tokens[i]!.line &&
    (i == 0 || tokens[i-1]!.line != tokens[i]!.line)

def read (tables : Family.Scope) (path : String) (tokens : Array Token) (i : Nat) (review := false) : Except String (Directive × Nat) := do
  let view := selectorView tokens i review
  if FamilyDirective.operation tokens i == "let" then
    let (key,v,next) ← StaticWord.read tables.constants path view.tokens view.start
    return (.family {names := #[key],rows := #[#[v]]},next+view.offset)
  if tokens[i+1]!.text == "if" then
    let (n,first) ← StaticWord.atLine tables.constants path view.tokens tokens[i]!.toSite (view.start+2)
    return (.condition (some (← n.condition path tokens[i+2]!.toSite)),first+view.offset)
  else if tokens[i+1]!.text == "else" then
    return (.condition none,i+2)
  else
    let (f,c) ← Pass.finish (familyHeader (some tables) (tokens[i+1]!.text == "expand")) {path,tokens := view.tokens,pos := view.start}
    let finish := c.pos+view.offset
    if tokens[finish-1]!.text == "]" || Rows.reaches tokens i (finish-1) 0 then return (.family f,finish)
    else failAt path tokens[i]!.toSite "S_SYNTAX" "keep a static selection on one logical line"

abbrev limit := Rows.indented

structure Region where
  stop : Nat
  shift : Nat

def region (path : String) (tokens : Array Token) (anchor : Token) (first : Nat) : Except String Region := do
  if first+1 ≥ tokens.size || tokens[first]!.column <= anchor.column || tokens[first]!.line == tokens[first-1]!.line then
    failAt path anchor.toSite "S_SYNTAX" "expected an indented static body"
  return ⟨limit tokens anchor.column first,tokens[first]!.column-anchor.column⟩

/-- A public binding includes every sibling. A private binding ends
    when a sibling leaves the issuing invocation. Keep a following
    static else with its condition, even across two invocations. -/
@[inline] def privateColumn? (tables : Family.Scope) (tokens : Array Token) (i : Nat) : Option (Nat → Nat) :=
  let head := tokens[i]!
  let key := tokens[i+1]!.text
  let plain := head.column-1
  let origin := tables.privateRoots head.line
  if !privateName key then none
  else if h : origin.owns key then some fun j =>
    let t := tokens[j]!
    if t.column != head.column then plain else
      let next := tables.privateRoots t.line
      let same := withPtrEq origin next (fun _ => next.owns key) (fun eq => eq ▸ h)
      if same || (t.text == "static" && alternative tokens j) then plain else head.column
  else none

/-- The nested slice also contains later sibling constants. Keep the
    caller's suffix if one of those bindings crosses the return. -/
def sharedSuffix (tables : Family.Scope) (ts : Array Token) (i first stop : Nat) : Bool := Id.run do
  if stop+1 ≥ ts.size || ts[stop]!.column != ts[i]!.column then return false
  for j in [first:stop] do
    let t := ts[j]!
    if t.column == ts[i]!.column && t.text == "static" && FamilyDirective.operation ts j == "let" then
      let name := ts[j+1]!.text
      if !privateName name || (tables.privateRoots ts[stop]!.line).owns name then return true
  return false

def area (tables : Family.Scope) (path : String) (tokens : Array Token) (i first : Nat) : Except String Region :=
  if FamilyDirective.operation tokens i == "let" then
    let stop := match privateColumn? tables tokens i with
      | some col =>
        let cut := Rows.untilColumn tokens col first
        if sharedSuffix tables tokens i first cut then limit tokens (tokens[i]!.column-1) first else cut
      | none => limit tokens (tokens[i]!.column-1) first
    .ok ⟨stop,0⟩
  else region path tokens tokens[i]! first

structure Level where
  column : Nat
  removed : Nat
  stop : Nat
  test : Option Bool

/-- An else can follow several closing levels. Only the if ending here
    at its own column supplies a test. An else itself supplies none. -/
def choose (path : String) (head : Token) (i : Nat) (levels : List Level) : Option Bool → Except String Bool
  | some b => .ok b
  | none =>
    let level := levels.find? fun l => l.column == head.column && l.stop == i
    StaticWord.otherwise path head.toSite (level.bind (·.test))

def scope (i : Nat) (active : List Level) := active.dropWhile (·.stop <= i)

/-- A copy needs new identities only if it contains private bindings.
    Names in scope at the selector still belong to their enclosing invocation. -/
def copyScope (tables : Family.Scope) (line : Nat) (ts : Array Token) : Option PrivateRoots :=
  -- A range or field projection can select a private name absent from the tokens.
  let indirect := fun (t : Token) =>
    let roots := tables.privateRoots t.sourceLine
    roots.selected?.isSome || roleMarker t.text && !roots.get.isEmpty
  if ts.any (fun t => privateName t.text || indirect t) then some (tables.privateRoots line)
  else none

def copyName (outer : PrivateRoots) (stamp key : String) : String :=
  if !privateName key || outer.owns key then key
  else Identifier.privatePrefix ++ stamp ++ key.drop Identifier.privatePrefix.length

def copyToken (outer : PrivateRoots) (line : Nat) (stamp : String) (t : Token) : Token :=
  if roleMarker t.text then
    {t with role := t.role.recordRange (.copy line stamp)}
  else
    let text := copyName outer stamp t.text
    let role := match t.role with
      | .privateWord key formal => .privateWord (if formal.isSome then key else copyName outer stamp key) formal
      | .composed marks =>
        -- The stamp lengthens the first private root and moves its suffix.
        let shifted := if text == t.text then marks else marks.map fun (off,m) =>
          if off == 0 then (0,{m with width := m.width + stamp.length}) else (off+stamp.length,m)
        TokenRole.composed shifted
      | role => role
    {t with text,role}

def copiedBody (outer : Option PrivateRoots) (line n : Nat) (body : Array Token) :=
  if n == 0 || outer.isNone then body
  else body.map (copyToken (outer.getD (.pure {})) line s!"s{line}_{n}_")

/-- A repeated invocation loses access to its new places before
    the next copy. A splice within one invocation keeps its places. -/
def repeatsCalls (tables : Family.Scope) (line : Nat) (body : Array Token) (repeated : Bool) :=
  let issuer := fun n => tables.sites[n-1]?.bind (·.statement?)
  repeated && !tables.sites.isEmpty &&
    body.any (fun t => (issuer t.line).any (fun id => issuer line != some id))

/-- A splice ends a logical line, even when the next copy of a single
    statement has the same source line number. Only `for` opens a scope. -/
def enclose (out : Array Token) (anchor : Token) (splice : Bool) (body : Array Token)
    (outer : Option PrivateRoots) (n : Nat) (repeated : Bool) :=
  let body := copiedBody outer anchor.line n body
  if splice then (out ++ body.pop).push (anchor.toSite.token (if repeated then "<splice>" else "\n"))
  else ((out.push (anchor.toSite.token "<indent>")) ++ body.pop).push (anchor.toSite.token "<dedent>")

/-- Parentheses can place an ordinary value named `static` on a fresh
    physical line. Directive recognition resumes at the next logical row. -/
def written (ts : Array Token) (first last removed : Nat) :=
  let row := ts.extract first last
  RowBinding.dedent row removed

open scoped Vive.Analysis.ResultOrder Lean.Order

/-- An issued initializer can have an open test inside a list whose
    shape was supplied already. Only an open list admits unknown rows. -/
structure Offer where
  supplied : Token → Bool
  openRows : Bool
  /-- Retain the instantiated tests for consumers of the selected operand. -/
  predicates : Bool := false
  copy? : Option (String → String) := none

/-- In a review, a skipped initializer leaves an input unbound.
    A new column copying that input still selects the old slot. -/
private def retainCopies (selection : Family) (offer : Option Offer) :=
  (offer.bind (·.copy?)).elim selection fun copied =>
    if !selection.names.any privateName then selection else
    let rows := selection.rows.map fun row => row.mapIdx fun i value =>
      if value == selection.names[i]! && privateName value then copied value else value
    {selection with rows}

mutual

def expand (pending : Option RowBinding.Context) (tables : Family.Scope) (path : String) (tokens : Array Token)
    (offer : Option Offer := none) : Except String (Array Token) :=
  let (pending,tokens) := RowBinding.rebind pending tables tokens
  if tokens.any (·.text == "static") then walk pending tables path tokens 0 [] #[] offer else .ok tokens
partial_fixpoint

def walk (pending : Option RowBinding.Context) (tables : Family.Scope) (path : String) (tokens : Array Token) (i : Nat)
    (levels : List Level) (out : Array Token) (offer : Option Offer := none) : Except String (Array Token) := do
  if i+1 ≥ tokens.size then return out.push tokens.back!
  let head := tokens[i]!
  let active := scope i levels
  let removed := (active.head?.map Level.removed).getD 0
  let anchor := {head with column := head.column-removed}
  if head.text != "static" || !(["for","expand","if","let"].contains (FamilyDirective.operation tokens i) || alternative tokens i) then
    let last := Rows.stop tokens i
    let row ← Elements.row pending i removed tables path (written tokens i last removed)
    walk pending tables path tokens last active (out ++ row) offer
  else
    let parsed := read tables path tokens i (offer.isSome && tokens[i+1]!.text == "for")
    -- A supplied slot may bind another value in the caller. Keep both
    -- arms for that row and evaluate its fixed neighbours normally.
    let both := offer.any fun o =>
      let control := FamilyDirective.operation tokens i
      let test := control == "let" || control == "if"
      parsed.toOption.isNone && (o.openRows || test) ||
        test && (tokens.extract (i+2) (Rows.stop tokens i)).any o.supplied
    let (kind,first) ← if both then pure (Directive.condition (some true),Rows.stop tokens i) else parsed
    let body ← area tables path tokens i first
    let retain := offer.any (·.predicates) &&
      (FamilyDirective.operation tokens i == "let" || both && tokens[i+1]!.text == "if")
    let out := if retain then out ++ tokens.extract i first else out
    match kind with
    | .condition test =>
      let enabled ← choose path head i levels test
      let level := Level.mk head.column (removed+body.shift) body.stop (if both then some false else test)
      let pos := if enabled then first else body.stop
      walk pending tables path tokens pos (level :: active) out offer
    | .family selection =>
      let selection := retainCopies selection offer
      let source := tokens.extract first body.stop
      let splice := tokens[i+1]!.text != "for"
      let repeated := repeatsCalls tables anchor.line source (splice && selection.rows.size > 1)
      let outer := if selection.rows.size > 1 then copyScope tables anchor.line source else none
      -- A selector consuming the suffix needs only its closing token after expansion.
      let marker := tokens.back!
      let rest := if body.stop+1 ≥ tokens.size then none else some (pending,tokens)
      let rows ← RowBinding.foldM pending i anchor.line first source (body.shift+removed) selection tables out tokens fun acc index bound context => do
        let nested ← expand (some context) tables path (bound.push marker) offer
        return enclose acc anchor splice nested outer index repeated
      rest.elim (.ok (rows.push marker)) fun next => walk next.1 tables path next.2 body.stop active rows offer
partial_fixpoint monotonicity by
  unfold RowBinding.foldM
  repeat' monotonicity
  all_goals cases rest <;> dsimp only [Option.elim] <;> repeat' monotonicity

end

end Static

def expandStatic (tables : Family.Scope) (path : String) (tokens : Array Token) :=
  Static.expand none tables path tokens

end Vive.Surface.Frame.Logical
