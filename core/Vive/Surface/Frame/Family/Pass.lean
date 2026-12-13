-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Projection
import Vive.Surface.Frame.Family.Instances

/-! Emit declaration-level copies and their source maps in one
    pass over the masked file. Statement fragments are expanded
    in the resulting rows once all definitions are in scope. -/
namespace Vive.Surface.Frame

def hasCodeLookup (line : Substring) : Bool :=
  Source.RowHead.begins line ["codes"] &&
    ((Source.codeParts (Source.lineTokens line)).1.drop 2).contains "lookup"

namespace FamilyPass
open scoped Vive.Analysis.ResultOrder
open FamilyOutput (Buffer)

structure State where
  pos : Nat := 0
  output : Buffer := {}
  expanded : Bool := false
  books : CodeProjection.Prefix := {}

inductive Kind where
  | hidden | lookup | project | definition | instance_ | selection | iteration | literal
  deriving BEq, DecidableEq

def classify (masked : Bool) (line : String) : Kind :=
  let row := line.toSubstring
  if masked then .hidden
  else if hasCodeLookup row then .lookup
  else if Source.projectedCollection row then .project
  else if FamilyDirective.defines row then .definition
  else if FamilyDirective.applies row then .instance_
  else if Source.Bodies.isNamespace row then .iteration
  else if FamilyDirective.selection row then if StaticBlock.needsScope line then .iteration else .selection
  else .literal

def original (line : Nat) (text : String) : ExpandedRow := ⟨text,{number:=line}⟩

def iteration (codes : Codes) (path : String) (header : ExpandedRow) :=
  if Source.Bodies.isNamespace header.text.toSubstring then .ok FamilyOutput.once
  else CodeProjection.select codes path header {}

def enclose (header : ExpandedRow) (b : Buffer) : Buffer :=
  if Source.Bodies.isNamespace header.text.toSubstring then
    {b with rows := (#[header] ++ b.rows).push (FamilyOutput.dedent header.origin.number)}
  else b

private def State.finish (s : State) (stop : Nat) (books : CodeProjection.Prefix) (rows : Buffer) : State :=
  let restored := rows.selectMode (s.pos+1) s.output.arithmetic
  ⟨stop,{restored with rows := s.output.rows ++ restored.rows},true,books⟩

def visit (path : String) (lines : Array String) (hidden : Std.HashSet Nat) (families : TemplateScope)
    (s : State) (sites := ColumnTypes.index lines) : Except String State := do
  let first := s.pos+1
  let line := lines[s.pos]!
  let out := s.output
  match classify (hidden.contains first) line with
  | .hidden => return ⟨first,{out with rows:=out.rows.push (original first line)},s.expanded,s.books⟩
  | .lookup =>
    let generated ← CodeLookup.expand path lines s.pos (Thunk.mk fun _ => ColumnTypes.preceding lines s.pos sites)
    return ⟨first,{out with rows:=out.rows ++ generated.map (original first)},true,s.books⟩
  | .project =>
    let group ← CodeProjection.expand path lines s.pos out.rows s.books families
    return ⟨group.next,{out with rows := out.rows ++ group.rows},true,group.books⟩
  | .definition => return ⟨FamilyBody.limit lines first,out,true,s.books⟩
  | .instance_ =>
    let use ← DeclarationFamily.application path line first families
    if FamilyOutput.needsCollections use then
      let books ← s.books.advance path out.rows
      return ⟨first,← FamilyOutput.namedSelection books.codes use first out,true,books⟩
    return ⟨first,← FamilyOutput.named use first out,true,s.books⟩
  | .iteration =>
    let books ← s.books.advance path out.rows
    let header := original first line
    let family ← iteration books.codes path header
    let body ← FamilyBody.read path lines first
    let rows ← FamilyOutput.instances books.codes path families hidden.contains ⟨family,body⟩ {} {arithmetic:=out.arithmetic}
    return s.finish body.stop books (enclose header rows)
  | .selection =>
    let b ← StaticBlock.read path lines s.pos
    if FamilyOutput.composed hidden.contains b then
      let books ← s.books.advance path out.rows
      let rows ← FamilyOutput.instances books.codes path families hidden.contains b {} {arithmetic:=out.arithmetic}
      return s.finish b.body.stop books rows
    else
      let rows ← FamilyOutput.selected path b out
      return ⟨b.body.stop,rows.selectMode first out.arithmetic,true,s.books⟩
  | .literal =>
    if let some stop := FamilyAssembly.leafEnd? lines s.pos then
      let books ← s.books.advance path out.rows
      let u := FamilyAssembly.leafUse path lines s.pos stop books.codes
      let rows ← FamilyAssembly.render u ""
      return ⟨stop,{out with rows := out.rows ++ rows.toArray},true,books⟩
    return ⟨first,out.add (original first line),s.expanded,s.books⟩

def run (path : String) (lines : Array String) (hidden : Std.HashSet Nat) (families : TemplateScope)
    (s : State := {}) (sites := ColumnTypes.index lines) : Except String State := do
  if s.pos < lines.size then run path lines hidden families (← visit path lines hidden families s sites) sites else return s
partial_fixpoint

/-- Statement fragments see the expanded module's imported and local
    tables. Finish its prefix on the first named assembly selection. -/
def State.collections (path : String) (s : State) : DeclarationFamily.BookSource :=
  Thunk.mk fun _ => (s.books.advance path s.output.rows).map (·.codes)

def prepare (path source : String) (imports : TemplateScope)
    (codes : Codes := {}) : Except String Prepared := do
  let input := Source.Comments.templateRows source
  let masked := Source.Comments.templateMask input
  let families ← Collection.scope path input.1 masked imports
  let out ← run path input.1 masked families {books := {groups := codes}}
  return ⟨families,input.2,out.expanded,out.output.rows,out.collections path⟩

end FamilyPass
end Vive.Surface.Frame
