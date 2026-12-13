-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Control

/-! Renaming continuations affects only the label in the running
    frame. The complete slots and heap are physical C values. -/
namespace ViveProofs.Renderer.Views.Group.Targets
open Vive.C.Views
open Control (name target)

def frame (f : Frame) := {f with label := name f.label}
def status : Status → Status
  | .running f => .running (frame f)
  | s => s

private theorem access_map (t : Transfer) :
    access vars guard_ (Control.byte t) slots heap = (access vars guard_ t slots heap).map frame := by
  cases gone : enabled (lookup vars slots) guard_ with
  | none => simp [Function.comp_def,access,gone]
  | some b =>
    cases b
    · simp [Function.comp_def,access,gone,Control.byte,Option.bind_map,frame]
    · cases act : t.action <;> simp [Function.comp_def,access,gone,Control.byte,act,frame]

private theorem failure_map (t : Packed) (get : Vive.C.Scalar.Lookup) :
    Packed.failure (Control.packed t).refusal get = (Packed.failure t.refusal get).map (Option.map name) := by
  cases h : t.refusal
  · simp [Packed.failure,Control.packed,h]
  · rename_i c
    cases c with
    | mk cond_ l =>
      cases x : test get cond_ <;> simp [Packed.failure,Control.packed,h,x]

private theorem apply_map (t : Packed) :
    (Control.packed t).apply host vars s m offset arg = (t.apply host vars s m offset arg).map frame := by
  cases act : t.action <;> simp [Function.comp_def,Packed.apply,Control.packed,act,frame]

private theorem packed_map (t : Packed) :
    packed host vars s m (Control.packed t) = (packed host vars s m t).map frame := by
  have same (get i) : (Control.packed t).arg get i = t.arg get i := rfl
  have idx : (Control.packed t).index = t.index := rfl
  simp only [packed,same,idx,failure_map,Option.bind_eq_bind,Option.map_bind,Option.bind_map,Function.comp_def]
  congr 1
  funext offset
  congr 1
  funext arg
  congr 1
  funext stop
  cases stop <;> first | exact apply_map t | rfl

theorem eval (b : Block) :
    (target b).eval vars slots heap host = (b.eval vars slots heap host).map status := by
  cases b with
  | gate t =>
    obtain ⟨e,lo,hi,a,z⟩ := t
    cases h : value (lookup vars slots) e <;>
      simp [Function.comp_def,target,Block.eval,Control.gate,Ordered.choose,Ordered.takes,status,frame,h]
    split <;> rfl
  | seeking _ | spanCopy _ | prefixScan _ | lanes _ | scan _ | copying _ | mapping _ | affine _ | rectangle _ | fill _ | capacity _ | preheader _ | opening _ | mark _ | increment _ | relocate _ | memmove _ | bounded _ | tiled _ | counted _ | product _ | calculation _ | call _ | jump _ | ret _ => rfl
  | borrow _ _ _ | assign _ _ _ | equal _ _ _ _ => simp [Function.comp_def,target,Block.eval,status,frame]
  | window w y n =>
    simp [Function.comp_def,target,Block.eval,status,frame]
    congr 1; funext child; cases child <;> simp [Function.comp_def,status,frame]
  | branch c y n =>
    simp [Function.comp_def,target,Block.eval,status,frame]
    congr 1; funext b; cases b <;> rfl
  | byte _ t => simp [Function.comp_def,target,Block.eval,access_map,Option.bind_map,status]
  | packed _ => simp [Function.comp_def,target,Block.eval,packed_map,Option.bind_map,status]

theorem running (step : (target b).eval vars slots heap host = some (.running ⟨l,out,after_⟩)) :
    ∃ raw, b.eval vars slots heap host = some (.running ⟨raw,out,after_⟩) ∧ name raw = l := by
  rw [eval] at step
  obtain ⟨_,ran,eq⟩ := Option.map_eq_some'.mp step
  cases ‹Status› <;> try contradiction
  rename_i f
  cases f with
  | mk loc _ _ =>
    cases eq
    exact ⟨loc,ran,rfl⟩

end ViveProofs.Renderer.Views.Group.Targets
