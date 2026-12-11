-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Graph
import ViveProofs.Scheduling.Relabel

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

open Machine (Frame Continuation)
open Scheduler (Task)

namespace Mask

def relabel (ds : Mask) : Relabel := ⟨id,ds.proc,ds.declaration⟩

abbrev frame (ds : Mask) := ds.relabel.frame
abbrev caller (ds : Mask) := ds.relabel.caller
abbrev stack (ds : Mask) := ds.relabel.stack
abbrev next (ds : Mask) := ds.relabel.next
abbrev leaf (ds : Mask) := ds.relabel.leaf
abbrev task (ds : Mask) := ds.relabel.task

@[simp] theorem active_eq (ds : Mask) : ds.task (.active a) = .active (ds.leaf a) := rfl
@[simp] theorem joining_eq (ds : Mask) : ds.task (.joining a s c l r) =
    .joining (ds.leaf a) s c (ds.task l) (ds.task r) := rfl
@[simp] theorem returned_eq (ds : Mask) : ds.task (.returned o hs bs) = .returned o hs bs := rfl

abbrev pair (ds : Mask) (v : Task × σ) := ds.relabel.pair v

theorem resolve (ds : Mask) (p : Checked) (name : String) :
    Machine.findProc (ds.graph p) name = (Machine.findProc p name).map ds.proc := by
  unfold Machine.findProc
  rw [lookup]
  cases p.findProc? name <;> rfl

@[simp] theorem entrySlots_eq (ds : Mask) (q : CheckedProc) (args : Slots) :
    entrySlots (ds.proc q) args = entrySlots q args := by simp [entrySlots]

@[simp] theorem frame_proc (ds : Mask) (f : Frame) : (ds.frame f).proc = ds.proc f.proc := rfl
@[simp] theorem frame_pc (ds : Mask) (f : Frame) : (ds.frame f).pc = f.pc := rfl
@[simp] theorem frame_slots (ds : Mask) (f : Frame) : (ds.frame f).slots = f.slots := rfl
@[simp] theorem stack_length (ds : Mask) (ks : List Continuation) : (ds.stack ks).length = ks.length := by simp [stack]

variable {f : Frame}

def unchanged (ds : Mask) (f : Frame) := (ds.proc f.proc).code[f.pc]? = f.proc.code[f.pc]?

theorem fetched (h : unchanged ds f) : (ds.proc f.proc).code[f.pc]! = f.proc.code[f.pc]! := by
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
  rw [h]

theorem machine (ds : Mask) (hit : unchanged ds f) :
    Machine.advance (ds.graph p) policy (ds.frame f) (ds.stack ks) mem =
      (Machine.advance p policy f ks mem).map ds.next := by
  apply ds.relabel.machine hit
  apply Relabel.Resolves.of_call
  intro name _ _ _ _ _ _
  exact ds.resolve p name

end Mask

end ViveProofs.Scheduling.Admission
