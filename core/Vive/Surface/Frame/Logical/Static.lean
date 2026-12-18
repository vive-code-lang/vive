-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Static.Elements
import Vive.Analysis.ResultOrder
import Vive.Surface.Syntax.Equality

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

def read (tables : Family.Scope) (path : String) (tokens : Array Token) (i : Nat) :
    Except String (Directive × Nat) := do
  FamilyDirective.requireLexical path tokens i
  let view := selectorView tokens i
  if FamilyDirective.operation tokens i == "let" then
    let (key,v,next) ← StaticWord.read tables.constants path view.tokens view.start
    return (.family {names := #[key],rows := #[#[v]]},next+view.offset)
  if tokens[i+1]!.text == "if" then
    let (n,first) ← StaticWord.atLine tables.constants path view.tokens tokens[i]!.toSite (view.start+2)
    let b ← n.condition path tokens[i+2]!.toSite
    return (.condition (some b),first+view.offset)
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
  let indirect := fun (t : Token) => roleMarker t.text && !(tables.privateRoots t.sourceLine).get.isEmpty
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
  let parent := tables.sites[line-1]?.bind (·.statement?)
  repeated && !tables.sites.isEmpty && body.any fun t =>
    tables.sites[t.line-1]?.any fun row =>
      row.statement?.any (fun id => parent != some id)

/-- A splice ends a logical line, even when the next copy of a single
    statement has the same source line number. Only `for` opens a scope. -/
def enclose (out : Array Token) (anchor : Token) (splice : Bool) (body : Array Token)
    (outer : Option PrivateRoots) (n : Nat) (repeated : Bool) :=
  let body := copiedBody outer anchor.line n body
  if splice then (out ++ body.pop).push (anchor.toSite.token (if repeated then "<splice>" else "\n"))
  else
    let row := {anchor.toSite.token "<indent>" with role := .iteration n}
    ((out.push row) ++ body.pop).push (anchor.toSite.token "<dedent>")

/-- Parentheses can place an ordinary value named `static` on a fresh
    physical line. Directive recognition resumes at the next logical row. -/
def written (ts : Array Token) (first last removed : Nat) :=
  let row := ts.extract first last
  RowBinding.dedent row removed

private def issue? (tables : Family.Scope) (t : Token) : Option (String × Nat × Nat) := do
  let row ← tables.sites[t.sourceLine-1]?
  guard row.fragment.isSome
  let issued := (row.token t.sourceColumn).uses row
  issued.findSome? fun (site,use) => match use with
    | .malformed col => some (site.1,site.2,col)
    | _ => none

def joinedHyphen (tables : Family.Scope) (t : Token) : Token :=
  if t.text != "-" then t else
  match issue? tables t with
  | none => t
  | some (file,line,_) => {t with part := .assembled file line t.ordinal}

def markedInput (tables : Family.Scope) (commands : Array Bool) (i : Nat) (t : Token) :=
  if commands[i]?.getD false then {t with role := .intrinsic} else joinedHyphen tables t

def boundInputs (pending : Option RowBinding.Context) (tables : Family.Scope) (tokens : Array Token) :=
  let (pending,ts) := RowBinding.rebind pending tables tokens
  let commands := WorkerSites.instructions pending.isNone ts
  let marked := !commands.isEmpty || !tables.sites.isEmpty && ts.any (·.text == "-")
  (pending,if marked then (ts.pop.mapIdx (markedInput tables commands)).push ts.back! else ts)

private def joins (src : Token) : Bool := Id.run do
  let input := src.text
  if input.contains Identifier.privatePrefix.front && Substitution.nameSpelling input then
    return match src.role with
      | .composed [(0,m)] => m.width < input.length
      | .composed _ => true
      | _ => !input.startsWith Identifier.privatePrefix
  if !input.contains '{' || Family.bracedName input then return false
  let .ok raw := lex "" input 1 | return false
  if !Substitution.joinedStart raw 0 then return false
  let (stop,_) := Template.gather raw 0 ""
  return stop+1 == raw.size && stop != (Template.piece raw 0 "" id).1

private def markedRow (row : RowOrigin) : Bool :=
  row.joins?.isSome || !row.changes.isEmpty && row.fragment.any fun source =>
    source.keys.fold (init := false) fun marked _ key =>
      marked || key.parameters.any (fun (_,uses) => uses.any (·.2 matches .malformed _))

def invalidName? (pending : Option RowBinding.Context) (tables : Family.Scope) (path : String)
    (tokens : Array Token) (first last : Nat) : Option Site := Id.run do
  if tables.sites.isEmpty && pending.isNone then return none
  let mut seen := 0
  let mut marked := false
  for j in [first:last] do
    let t := tokens[j]!
    if t.text == "-" then continue
    if t.sourceLine != seen then
      seen := t.sourceLine
      marked := tables.sites[seen-1]?.any markedRow
    if marked then if let some (file,line,col) := issue? tables t then
      return some (if file == path then Site.atPosition line col else t.toSite)
    let some p := pending | continue
    let some src := p.template[j]? | continue
    if t.text == src.text then continue
    let value := t.operandName.text
    let path := Substitution.selectionPath p.template j (j+1)
    let member := j > 0 && p.template[j-1]!.text == "::"
    if (member || path && !Identifier.validPath (Source.labelPath value) true) &&
        !Substitution.nameSpelling value then return some t.toSite
    if joins src && !Substitution.nameSpelling value then
      let ctx := p.inside j
      -- The row can bind an already constructed name to an arbitrary value.
      if (ctx.lexical.binding? ctx.env src 0 src.text src.text).isSome then continue
      return some t.toSite
  return none

def issuedNames (pending : Option RowBinding.Context) (tables : Family.Scope) (path : String)
    (tokens : Array Token) (first last : Nat) : Except String Unit :=
  match invalidName? pending tables path tokens first last with
  | some site => failAt path site "S_SYNTAX" "joined inputs must form one name"
  | none => .ok ()

open scoped Vive.Analysis.ResultOrder Lean.Order

mutual

def expandWith (pending : Option RowBinding.Context) (tables : Family.Scope) (path : String) (tokens : Array Token) : Except String (Array Token) :=
  let (pending,tokens) := boundInputs pending tables tokens
  if tokens.any (·.text == "static") then walkWith pending tables path tokens 0 [] #[] else
    (issuedNames pending tables path tokens 0 tokens.size).map fun _ => tokens
partial_fixpoint

def walkWith (pending : Option RowBinding.Context) (tables : Family.Scope) (path : String) (tokens : Array Token) (i : Nat)
    (levels : List Level) (out : Array Token) : Except String (Array Token) := do
  if i+1 ≥ tokens.size then return out.push tokens.back!
  let head := tokens[i]!
  let active := scope i levels
  let removed := (active.head?.map Level.removed).getD 0
  let anchor := {head with column := head.column-removed}
  issuedNames pending tables path tokens i (Rows.stop tokens i)
  if head.text != "static" || !(["for","expand","if","let"].contains (FamilyDirective.operation tokens i) || alternative tokens i) then
    let last := Rows.stop tokens i
    let row ← Elements.rowWith pending i removed tables path (written tokens i last removed)
    walkWith pending tables path tokens last active (out ++ row)
  else
    let (kind,first) ← read tables path tokens i
    let body ← area tables path tokens i first
    match kind with
    | .condition test =>
      let enabled ← choose path head i levels test
      let level := Level.mk head.column (removed+body.shift) body.stop test
      let pos := if enabled then first else body.stop
      walkWith pending tables path tokens pos (level :: active) out
    | .family selection =>
      let source := tokens.extract first body.stop
      let splice := tokens[i+1]!.text != "for"
      let repeated := repeatsCalls tables anchor.line source (splice && selection.rows.size > 1)
      let outer := if selection.rows.size > 1 then copyScope tables anchor.line source else none
      -- A selector consuming the suffix needs only its closing token after expansion.
      let marker := tokens.back!
      let rest := if body.stop+1 ≥ tokens.size then none else some (pending,tokens)
      let rows ← RowBinding.foldM pending i anchor.line first source (body.shift+removed) selection tables out fun acc index bound context => do
        let nested ← expandWith (some context) tables path (bound.push marker)
        return enclose acc anchor splice nested outer index repeated
      rest.elim (.ok (rows.push marker)) fun next =>
        walkWith next.1 tables path next.2 body.stop active rows
partial_fixpoint monotonicity by
  unfold RowBinding.foldM
  repeat' monotonicity
  all_goals cases rest <;> dsimp only [Option.elim] <;> repeat' monotonicity

end

end Static

end Vive.Surface.Frame.Logical
