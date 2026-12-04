-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Lookup
import Vive.Surface.Frame.Family.Instances

/-! Emit declaration-level copies and their source maps in one
    pass over the masked file. Statement fragments are expanded
    in the resulting rows once all definitions are in scope. -/
namespace Vive.Surface.Frame

def hasCodeLookup (line : Substring) : Bool :=
  Source.RowHead.begins line ["codes"] &&
    ((Source.lineTokens line).drop 2).contains "lookup"

namespace FamilyPass
open scoped Vive.Analysis.ResultOrder
open FamilyOutput (Buffer)

structure State where
  pos : Nat := 0
  output : Buffer := {}
  expanded : Bool := false

inductive Kind where
  | hidden | lookup | definition | instance_ | selection | literal
  deriving BEq, DecidableEq

def classify (masked : Bool) (line : String) : Kind :=
  let row := line.toSubstring
  if masked then .hidden
  else if hasCodeLookup row then .lookup
  else if FamilyDirective.defines row then .definition
  else if FamilyDirective.starts row "instantiate" then .instance_
  else if FamilyDirective.selection row then .selection
  else .literal

def original (line : Nat) (text : String) : ExpandedRow := ⟨text,{number:=line}⟩

def visit (path : String) (lines : Array String) (hidden : Std.HashSet Nat) (families : DeclarationFamilies)
    (s : State) : Except String State := do
  let first := s.pos+1
  let line := lines[s.pos]!
  let out := s.output
  match classify (hidden.contains first) line with
  | .hidden => return ⟨first,{out with rows:=out.rows.push (original first line)},s.expanded⟩
  | .lookup =>
    let generated ← CodeLookup.expand path lines s.pos
    return ⟨first,{out with rows:=out.rows ++ generated.map (original first)},true⟩
  | .definition => return ⟨FamilyBody.limit lines first,out,true⟩
  | .instance_ =>
    let use ← DeclarationFamily.application path line first families
    return ⟨first,← FamilyOutput.named use first out,true⟩
  | .selection =>
    let b ← StaticBlock.read path lines s.pos
    return ⟨b.body.stop,← FamilyOutput.dispatch path families hidden.contains b out,true⟩
  | .literal => return ⟨first,out.add (original first line),s.expanded⟩

def run (path : String) (lines : Array String) (hidden : Std.HashSet Nat) (families : DeclarationFamilies)
    (s : State := {}) : Except String State := do
  if s.pos < lines.size then run path lines hidden families (← visit path lines hidden families s) else return s
partial_fixpoint

structure Prepared where
  families : DeclarationFamilies
  hidden : Std.HashSet Nat
  expanded : Bool
  rows : Array ExpandedRow

def prepare (path source : String) (imports : DeclarationFamilies) : Except String Prepared := do
  let (lines,hidden) := Source.Comments.templateRows source
  let families ← Collection.scope path lines hidden imports
  let out ← run path lines hidden families
  return ⟨families,hidden,out.expanded,out.output.rows⟩

end FamilyPass
end Vive.Surface.Frame
