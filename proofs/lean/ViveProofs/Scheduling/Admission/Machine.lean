-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Graph
import ViveProofs.Scheduling.Relabel

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

open Machine (Frame Continuation Next)
open Scheduler (Activation Task)

namespace Mask

def relabel (ds : Mask) : Relabel := ⟨id,ds.proc,ds.declaration⟩

def frame (ds : Mask) (f : Frame) := {f with proc := ds.proc f.proc}
def caller (ds : Mask) (k : Continuation) := {k with caller := ds.frame k.caller}
def stack (ds : Mask) (ks : List Continuation) := ks.map ds.caller

def next (ds : Mask) : Next → Next
  | .stop reason mem => .stop reason mem
  | .next f ks mem => .next (ds.frame f) (ds.stack ks) mem

def leaf (ds : Mask) (a : Activation) := {a with frame := ds.frame a.frame,stack := ds.stack a.stack}

abbrev task (ds : Mask) := ds.relabel.task

@[simp] theorem active_eq (ds : Mask) : ds.task (.active a) = .active (ds.leaf a) := rfl
@[simp] theorem joining_eq (ds : Mask) : ds.task (.joining a s c l r) =
    .joining (ds.leaf a) s c (ds.task l) (ds.task r) := rfl
@[simp] theorem returned_eq (ds : Mask) : ds.task (.returned o hs bs) = .returned o hs bs := rfl

def pair (ds : Mask) (v : Task × σ) := (ds.task v.1,v.2)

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
  unfold Machine.advance
  unfold frame
  dsimp only
  rw [hit]
  cases f.proc.code[f.pc]? with
  | none => rfl
  | some instr =>
    dsimp only
    split
    · simp [stack,caller,frame,List.foldl_map,Except.map,next]
      rfl
    · cases ks <;> rfl
    · rfl
    · rename_i name types args windows yes no
      simp only [resolve,bind,Except.bind]
      cases k : prepareCall f.slots args windows with
      | error => rfl
      | ok v =>
        cases v with
        | none => rfl
        | some pair_ =>
          obtain ⟨_,_⟩ := pair_
          cases found : Machine.findProc p name with
          | error => rfl
          | ok q =>
            simp [found,pure,Except.pure,Except.map,Machine.frame,next]
            split <;> rfl
    · rename_i op yes no _
      simp
      cases runOp policy f.slots mem op <;> rfl

end Mask

end ViveProofs.Scheduling.Admission
