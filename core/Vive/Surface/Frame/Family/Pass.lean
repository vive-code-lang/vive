-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Projection
import Vive.Surface.Frame.Family.Instances

/-! Emit declaration-level copies and their source maps in one
    pass over the masked file. Statement fragments are expanded
    in the resulting rows once all definitions are in scope. -/
namespace Vive.Surface.Frame

namespace FamilyPass
open scoped Vive.Analysis.ResultOrder
open FamilyOutput (Buffer)

structure State where
  pos : Nat := 0
  output : Buffer := #[]
  expanded : Bool := false
  books : CodeProjection.Prefix := {}

inductive Kind where
  | hidden | lookup | project | definition | instance_ | selection | literal
  deriving BEq, DecidableEq

def classify (masked : Bool) (line : String) : Kind :=
  let row := line.toSubstring
  if masked then .hidden
  else if hasCodeLookup row then .lookup
  else if Source.projectedCollection row then .project
  else if FamilyDirective.defines row then .definition
  else if FamilyDirective.applies row then .instance_
  else if Source.Bodies.isNamespace row || FamilyDirective.selection row then .selection
  else .literal

def original (line : Nat) (text : String) : ExpandedRow := ⟨text,{number:=line}⟩

inductive Selection where
  | literal (block : StaticBlock)
  | scoped (read : Codes → Except String StaticBlock)

/-- An importer can ask whether the block needs preceding declarations
    without resolving its selector or reading the contents of a namespace. -/
def selection (path : String) (lines : Array String) (mask : Nat → Bool) (i : Nat) :
    Except String Selection := do
  if Source.Bodies.isNamespace lines[i]!.toSubstring then
    return .scoped fun _ => do return ⟨FamilyOutput.once,← FamilyBody.read path lines (FamilyBody.groupEnd lines i)⟩
  let (ts,first) ← StaticBlock.header path lines i
  let (binders,c) ← Pass.finish (Family.loopHead false false) {path,tokens:=ts}
  let read := fun scope => do
    let (f,_) ← Pass.finish (binders.select scope <* Surface.expect "<eof>") c
    return (⟨f,← FamilyBody.read path lines first⟩ : StaticBlock)
  if Family.namedSource c.tokenAt.text || Family.Range.computed ts c.pos || ts.any (·.text == "::") c.pos then
    return .scoped fun codes => read (some (Family.Scope.inRows codes {}))
  let b ← read none
  return if FamilyOutput.composed mask b then .scoped (fun _ => .ok b) else .literal b

def iteration (path : String) (lines : Array String) (mask : Nat → Bool) (s : State) :
    Except String (StaticBlock × Option CodeProjection.Prefix) := do
  match ← selection path lines mask s.pos with
  | .literal b => return (b,none)
  | .scoped read =>
    let books ← s.books.advance path s.output
    return (← read books.codes,some books)

def enclose (header : ExpandedRow) (b : Buffer) : Buffer :=
  if Source.Bodies.isNamespace header.text.toSubstring then
    (#[header] ++ b).push (FamilyOutput.dedent header.origin.number)
  else b

def visit (path : String) (lines : Array String) (hidden : Std.HashSet Nat) (families : TemplateScope)
    (s : State) : Except String State := do
  let first := s.pos+1
  let line := lines[s.pos]!
  let out := s.output
  match classify (hidden.contains first) line with
  | .hidden => return ⟨first,out.push (original first line),s.expanded,s.books⟩
  | .lookup =>
    let generated ← CodeLookup.expand path lines s.pos
    return ⟨first,out ++ generated.map (original first),true,s.books⟩
  | .project =>
    let group ← CodeProjection.expand path lines s.pos out s.books
    return ⟨group.next,out ++ group.rows,true,group.books⟩
  | .definition => return ⟨FamilyBody.limit lines (FamilyBody.groupEnd lines s.pos) (FamilyDirective.assembly line.toSubstring),out,true,s.books⟩
  | .instance_ =>
    let head := FamilyBody.group lines s.pos
    let use ← DeclarationFamily.application path head.2 first families
    if FamilyOutput.needsCollections use then
      let books ← s.books.advance path out
      let batch ← FamilyOutput.namedSelection books.codes path families use {line := first} out
      return ⟨head.1,batch,true,books⟩
    let site := {line := first : FamilyInstance}
    let rows ← FamilyOutput.named use site out
    return ⟨head.1,rows,true,s.books⟩
  | .selection =>
    let (b,scope?) ← iteration path lines hidden.contains s
    if let some books := scope? then
      let rows ← FamilyOutput.instances (books.codes (b.family.rows.size > 1)) path families hidden.contains b {} #[]
      return ⟨b.body.stop,out ++ enclose (original first line) rows,true,books⟩
    else
      let rows ← FamilyOutput.selected path b out
      return ⟨b.body.stop,rows,true,s.books⟩
  | .literal =>
    if let some stop := FamilyAssembly.leafEnd? lines s.pos then
      let books ← s.books.advance path out
      let u := FamilyAssembly.leafUse path lines s.pos stop books.codes
      let rows ← FamilyAssembly.render u ""
      return ⟨stop,out ++ rows.toArray,true,books⟩
    return ⟨first,out.push (original first line),s.expanded,s.books⟩

def run (path : String) (lines : Array String) (hidden : Std.HashSet Nat) (families : TemplateScope)
    (s : State := {}) : Except String State := do
  if s.pos < lines.size then run path lines hidden families (← visit path lines hidden families s) else return s
partial_fixpoint

/-- Statement fragments see the expanded module's imported and local
    tables. Finish its prefix on the first named assembly selection. -/
def State.collections (path : String) (s : State) : DeclarationFamily.BookSource :=
  Thunk.mk fun _ => (s.books.advance path s.output).map (·.codes)

def prepare (path source : String) (imports : TemplateScope)
    (codes : Codes := {}) (providers : Collection.Providers := {}) : Except String Prepared := do
  let doc := providers.read path source
  let families ← doc.scope imports
  let out ← run path doc.lines doc.hidden families {books := {groups := codes}}
  return ⟨families,out.expanded,out.output,out.collections path⟩

end FamilyPass
end Vive.Surface.Frame
