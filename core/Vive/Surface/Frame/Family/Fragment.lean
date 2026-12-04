-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Pass

/-! Expand nested statement fragments while keeping the input's
    lexical indentation and the selected definition's sites. A
    pending row remembers the names on its own enclosing path. -/
namespace Vive.Surface.Frame.FamilyFragment
open scoped Vive.Analysis.ResultOrder
open DeclarationFamily (Use)

abbrev Pending := ExpandedRow × List String

def invokes (row : ExpandedRow) := FamilyDirective.invokes row.text.toSubstring

def file (path : String) (r : ExpandedRow) := r.origin.file.getD path

def locate (path : String) (r : ExpandedRow) :=
  LocatedMessage.locate (fun line => if line == r.origin.number then some r.origin else none) (some (file path r))

def indentation (r : ExpandedRow) := r.text.take (r.text.length-r.text.trimLeft.length)

def resolve (path : String) (fs : DeclarationFamilies) (row : ExpandedRow) (active : List String) :
    Except String Use := do
  let f := file path row
  let n := row.origin.number
  let use ← (DeclarationFamily.application f row.text n fs true).mapError (locate path row)
  if active.contains use.name then
    let col := row.origin.column ((indentation row).length+1)
    failAt f (Site.atPosition n col) "S_SYNTAX" s!"recursive statement fragment '{use.name}'"
  return use

/-- Rendering from the last row to the first puts them in source
    order at the head of the pending work. -/
def prepend (use : Use) (pad : String) (active : List String) : Nat → List Pending → Except String (List Pending)
  | 0, stack => .ok stack
  | k+1, stack => do
    let row ← use.family.expandRow k use.bindings pad
    prepend use pad active k ((row,active)::stack)

def drain (path : String) (fs : DeclarationFamilies) (stack : List Pending) (rows : Array ExpandedRow) :
    Except String (Array ExpandedRow) := do
  match stack with
  | [] => return rows
  | (row,active)::tail =>
    if invokes row then
      let use ← resolve path fs row active
      let pending ← prepend use (indentation row) (use.name::active) use.family.body.size tail
      drain path fs pending rows
    else drain path fs tail (rows.push row)
partial_fixpoint

structure Batch where
  expanded : Bool
  rows : Array ExpandedRow

def visit (path : String) (fs : DeclarationFamilies) (masked : Bool) (row : ExpandedRow) (out : Batch) :
    Except String Batch := do
  if !masked && invokes row then return ⟨true,← drain path fs [(row,[])] out.rows⟩
  else return {out with rows:=out.rows.push row}

def walk (path : String) (fs : DeclarationFamilies) (src : Array ExpandedRow) (mask : Std.HashSet Nat)
    (pos : Nat) (out : Batch) : Except String Batch := do
  if live : pos < src.size then
    let next ← visit path fs (mask.contains (pos+1)) src[pos] out
    walk path fs src mask (pos+1) next
  else return out
termination_by src.size-pos

/-- Declaration expansion can change physical line numbers. In
    that case the next pass masks the emitted text and uses each
    row's origin for error reporting. -/
def hidden (p : FamilyPass.Prepared) :=
  if p.expanded then Source.Comments.hidden (Expansion.pack p.rows).source else p.hidden

def execute (path : String) (p : FamilyPass.Prepared) : Except String Batch :=
  if p.rows.any invokes then walk path p.families p.rows (hidden p) 0 ⟨p.expanded,#[]⟩
  else pure ⟨p.expanded,p.rows⟩

def finish (path : String) (p : FamilyPass.Prepared) : Except String (Option Expansion) := do
  let out ← execute path p
  return if out.expanded then some (Expansion.pack out.rows) else none

end Vive.Surface.Frame.FamilyFragment
