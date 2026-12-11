-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Link.Frame
import Vive.Core.Reference.Machine

/-! Equal byte sources initialize the same local slots given the same
    arguments. Both ordinary returns expose all final slots. -/
namespace Vive.Compiler.Correspondence.Link
open Core Reference Reference.Machine

theorem entrySlots_sources {a b : CheckedProc}
    (sources : a.decl.locals.toArray.map Slot.byteSource = b.decl.locals.toArray.map Slot.byteSource)
    (args : Slots) :
    entrySlots a args = entrySlots b args := by
  let init := fun (source : Option ByteSource) => (source.bind (initialView args)).map Value.byteView
  have same := congrArg (fun src : Array (Option ByteSource) => args ++ src.map init) sources
  simp only [Array.map_map] at same
  exact same

theorem entrySlots_eq (h : SameFrame a.decl b.decl) (args : Slots) :
    entrySlots a args = entrySlots b args := entrySlots_sources h.2.2.2.2 args

def outcome : Stop → Option (Bool × Slots)
  | .returned ok slots => some (ok,slots)
  | .fault _ => none

/-- Moving a definition changes its location in a fault diagnostic. Preserve
    the fault, the final memory and every slot of either ordinary return. -/
def observation : Result (Stop × Memory) → Result (Option (Bool × Slots) × Memory)
  | .error msg => .error msg
  | .ok (stop,m) => .ok (outcome stop,m)

end Vive.Compiler.Correspondence.Link
