-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.ResultOrder
import Vive.Surface.Frame.Family.Binding

/-! Expand inline static selectors into ordered operands. -/
namespace Vive.Surface.Frame.Logical

private def quotedName (t : Token) :=
  Template.suppliedQuote t ||
    (t.role matches .composed _ | .ordinary) &&
      if t.text.front == '`' then Family.followsQuote t.text
      else Template.nameChar t.text.front && t.text.contains '`'

/-- Once the enclosing rows have selected an input, a quoted component
    contributes its letters to a longer name. A whole quote still names
    the protected input. Move retained marks with their components. -/
def renderedName (t : Token) : Token :=
  if !quotedName t then t else
    let letters := fun (s : String) => s.replace "`" ""
    let name := letters t.text
    if name == Source.memberName t.text || !Identifier.valid name true then t else
      if let .composed marks := t.role then
        RowBinding.compose t marks letters fun _ _ value => (letters value,true)
      else {t with text := name}

def renderedNames (ts : Array Token) :=
  if ts.any quotedName then
    match ts.back? with
    | none => ts
    | some marker => ((rowTemplate ts.pop).map renderedName).push marker
  else ts

private def selectorRange (ts : Array Token) (i : Nat) : Option (Nat × Nat) := do
  let op := FamilyDirective.operation ts i
  if op == "let" || op == "if" then
    let first := if op == "if" then i+2 else
      let k := FamilyDirective.binderHead ts i
      k + FamilyDirective.markerIndex ts[k+1]!.text + 1
    return (first,StaticWord.lineEnd ts ts[i]!.line first)
  let sep ← Family.loopSeparator? ts (i+2) (fun _ => false)
  guard (ts[sep+1]?.any (·.text == "["))
  let first := sep+2
  return (first,min (Template.bracketEnd ts first 1) (ts.size-1))

/-- A rendered header is a slice of the source stream. A local cursor
    translates its first unconsumed token by the offset. -/
structure SelectorView where
  tokens : Array Token
  start : Nat
  offset : Nat

/-- Keep a copied name with a fixed prefix and an open suffix in
    one column. Lists and expressions already form a single cell. -/
private def joinedInput (t : Token) :=
  t.text.contains '{' && t.text != "{" && !Family.groupCell t.text &&
    (!Family.bracedName t.text || t.text.contains '`')

/-- Preserve the selected neighbours of a column supplied by the caller. -/
private def openCells (values : Array Token) (marker : Token) (joined : Bool) (supplied : Token → Bool) := Id.run do
  let tokens := values.push marker
  let mut out := #[]
  let mut stop := 0
  for i in [:values.size] do
    if i < stop then continue
    if let some (last,t) := Family.openNumber? {path := "",tokens,pos := i} supplied then
      out := out.push t
      stop := i+last+1
      continue
    let t := values[i]!
    let t := if Family.bracedName t.text && supplied t then {t with text := "`" ++ t.text ++ "`"}
      else if joined && joinedInput t then
        {t with text := "`" ++ t.text.replace "`" "" ++ "`"} else t
    out := out.push t
  return out

/-- Mark inputs before an enclosing local column can bind the same
    spelling. A joined name gets its prefix and suffix at selection. -/
def inputCells (ts : Array Token) (supplied : Token → Bool) := Id.run do
  let mut first := 0
  let mut out := #[]
  for i in [:ts.size] do
    if i < first || ts[i]!.text != "static" || ts[i+1]?.all (·.text != "for") then continue
    let some (start,stop) := selectorRange ts i | continue
    unless ts.any supplied start stop do continue
    let values := rowTemplate (ts.extract start stop)
    out := out ++ ts.extract first start ++ openCells values ts.back! false supplied
    first := stop
  return if first == 0 then ts else out ++ ts.extract first ts.size

/-- Evaluate the selected expression or list after the enclosing rows
    have supplied its inputs. Share the stream for an unchanged header
    and copy only this directive when a name needs assembly. -/
def selectorView (ts : Array Token) (i : Nat) (supplied? : Option (Token → Bool) := none) : SelectorView := Id.run do
  let raw := SelectorView.mk ts i 0
  let some (first,last) := selectorRange ts i | return raw
  let open_ := supplied?.any fun supplied => ts.any (fun t => supplied t || joinedInput t) first last
  unless open_ || ts.any quotedName first last do return raw
  let some marker := ts.back? | return raw
  let values := ts.extract first last
  let names := (rowTemplate values).map renderedName
  let names := supplied?.elim names (openCells names marker true)
  let header := (ts.extract i first ++ names).push marker
  return ⟨header,0,i+(values.size-names.size)⟩

namespace Static.Elements

/-- Group an expression to preserve precedence. A column can use a
    place directly so a shared suffix still identifies the receiver. -/
def append (opening : Token) (out item : Array Token) : Array Token :=
  if opening.isDelimiter && Column.simple item then out ++ item else
  let next := if out.isEmpty || opening.isDelimiter then out else out.push (opening.toSite.token ",")
  ((next.push opening) ++ item).push (opening.toSite.token ")")

def read (tables : Family.Scope) (path : String) (ts : Array Token) (i : Nat)
    (close : String) : Except String (Family × Nat × Nat) := do
  let view := selectorView ts i
  let (f,c) ← Pass.finish (familyHeader (some tables)) {path,tokens:=view.tokens,pos:=view.start}
  let finish := c.pos+view.offset
  let site := ts[i]!.toSite
  let arrow := ts[finish]!
  unless arrow.text == "=>" do
    failAt path site "S_SYNTAX" "expected => after static element selection"
  let first := finish+1
  let some stop := elementEnd? ts first [close] |
    failAt path site "S_SYNTAX" s!"expected {close} after the static element"
  unless first < stop do failAt path site "S_SYNTAX" "expected a static element expression"
  return (f,first,stop)

/-- A literal field called `static` does not start a selection. -/
def pending (ts : Array Token) (i := 0) : Bool :=
  if h : i+1 < ts.size then
    (ts[i].text == "static" && (elementClose? ts i).isSome) || pending ts (i+1)
  else false
termination_by ts.size-i

open scoped Vive.Analysis.ResultOrder Lean.Order

def walk (outer : Option RowBinding.Context) (tables : Family.Scope) (path : String) (ts : Array Token) (i : Nat)
    (acc : Array Token) : Except String (Array Token) := do
  if live : i+1 < ts.size then
    match elementClose? ts (i+1) with
    | none => walk outer tables path ts (i+1) (acc.push ts[i])
    | some close =>
      let (f,first,stop) ← read tables path ts (i+1) close
      let site := ts[i+1].toSite
      let column := close == "]" && Column.selected ts i
      if column && f.rows.size < 2 then
        failAt path site "S_SYNTAX" "expected at least two selected column operands"
      let opening := if column then site.delimiter "(" else site.token "("
      let source := ts.extract first stop
      let cells ← RowBinding.foldM outer (i+1) opening.line first source 0 f tables #[] ts fun out _ bound context => do
        let item ← if pending bound then walk (some context) tables path (bound.push ts.back!) 0 #[] else .ok bound
        return append opening out item
      let bracket := if column then ts[i].toSite.delimiter "[" else ts[i]
      walk outer tables path ts (max (i+1) stop) (acc.push bracket ++ cells)
  else return acc
partial_fixpoint monotonicity by unfold RowBinding.foldM; repeat' monotonicity

/-- Match a copied line to the enclosing template before binding
    its selectors. Nested operands then own their entire template. -/
def window (first size removed : Nat) (c : RowBinding.Context) : RowBinding.Context :=
  {c with template := RowBinding.dedent (c.template.extract first (first+size)) removed,
          scopes := c.scopes.extract first (first+size)}

def row (outer : Option RowBinding.Context) (first removed : Nat)
    (tables : Family.Scope) (path : String) (ts : Array Token) :=
  if pending ts then
    walk (outer.map (window first ts.size removed)) tables path (ts.push (ts.back!.toSite.token "<eof>")) 0 #[]
  else .ok ts

end Static.Elements
end Vive.Surface.Frame.Logical
