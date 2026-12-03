-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Call
import ViveProofs.Exports.Inputs
import ViveProofs.Specification.Refinement

/-! The optimizer preserves the entire public frame. Project its
    observation onto the argument selected for publication by the wrapper. -/
namespace ViveProofs.Exports
open Vive.Core Reference
open Vive.Compiler.Correspondence
open Vive.Compiler.Optimization (Outcome observed)
open Vive.Compiler.Rendered (ExportCall Path)
open Specification (Completed)

private def valueAt (i : Nat) (ok : Bool) (vs : List (Option Value)) :=
  if ok then vs[i]?.join.bind Renderer.Workers.raw else none

private theorem from_slots {arity : Nat} (at_ : i < arity) (ok : Bool) (slots : Slots) :
    valueAt i ok ((List.range arity).map fun j => slots[j]!) = sourceResult i ok slots := by
  simp [valueAt,sourceResult,at_,CallInventory.value_eq_join]

/-- A return observation of a closed Reference body, projected to
    the value published at one public slot. -/
def Answer (p : Checked) (root : String) (policy : RunPolicy) (args : Slots) (m : Memory)
    (i : Nat) (ok : Bool) (bits : Option UInt64) :=
  ∃ slots, Completed p root policy Provider.closed args m () (some (ok,slots)) m () ∧
    sourceResult i ok slots = bits

private theorem projected {p : Checked} (entry : p.findProc? root = some proc) (at_ : i < proc.decl.args.length) :
    Answer p root policy args m i ok bits ↔
      ∃ vs, Outcome p root policy Provider.closed args m () (some (ok,vs)) m () ∧ valueAt i ok vs = bits := by
  constructor
  · rintro ⟨_,⟨q,stop,found,ran,status⟩,value⟩
    cases Option.some.inj (entry.symm.trans found)
    cases stop with
    | fault _ => cases status
    | returned b slots =>
      cases status
      exact ⟨_, ⟨_,_,entry,ran,rfl⟩, (from_slots at_ _ _).trans value⟩
  · rintro ⟨_,⟨q,stop,found,ran,status⟩,value⟩
    cases Option.some.inj (entry.symm.trans found)
    cases stop with
    | fault _ => cases status
    | returned b slots =>
      cases status
      exact ⟨_, ⟨_,_,entry,ran,rfl⟩, (from_slots at_ _ _).symm.trans value⟩

private theorem path_iff (path : Path source root target) (entry : source.findProc? root = some proc)
    (inputs : FrameOccupancy.Composition.Inputs source.records proc.decl args) :
    Outcome source root policy Provider.closed args m () result m () ↔
      Outcome target root policy Provider.closed args m () result m () := by
  cases path with
  | direct => rfl
  | optimized cert =>
    have supply : Provider.Supplies source (Provider.closed (σ := Unit))
        (FrameOccupancy.Composition.Supply source.records) := by
      intro _ _ _ _ _ _ _ _ _ _ bad
      exact bad.elim
    exact cert.outcomes (cert.requires_of entry inputs supply)

theorem width (c : ExportCall input source root r) : c.original.decl.args.length = c.call.inputs.length + 1 :=
  (same_frame c.path c.found c.call.image.selected).1.trans (arity c.call.shape)

theorem answers_iff (c : ExportCall input source root r) (bound : Carriers c.call.inputs xs) :
    Answer source root policy (arguments c.call.inputs xs) m c.call.inputs.length ok bits ↔
      Answer c.target root policy (arguments c.call.inputs xs) m c.call.inputs.length ok bits := by
  have left := width c
  have right := arity c.call.shape
  rw [projected c.found (by omega), projected c.call.image.selected (by omega)]
  simp only [path_iff c.path c.found (source_inputs c bound)]

end ViveProofs.Exports
