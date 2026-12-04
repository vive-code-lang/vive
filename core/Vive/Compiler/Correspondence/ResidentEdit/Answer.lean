-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ResidentEdit.Values
import Vive.Core.Reference.FrameOccupancy.Facts

/-! Public frames admit arbitrary state columns. A handler's first
    live value and its remaining public slots determine its answer. -/
namespace Vive.Compiler.Correspondence.ResidentEdit
open Core Reference

theorem Answer.size (y : Answer) : (y.args n).size = n+1 := by simp [args,frame]

theorem Answer.width (y : Answer) (x : Input) : (y.out x n).size = (x.args n).size := by
  simp only [out,Input.args,frame,List.size_toArray,List.length_append,List.length_map]
  cases x.owner <;> rfl

def Answer.accept (holder : Value) (slots : Slots) (m : Memory) := Answer.mk holder (fun i => slots[i+1]!) m

theorem Answer.prefix_ (slot : liveAt s 0 = .ok v) (fits : n+1 ≤ s.size) : Library.Prefix ((accept v s m).args n) s := by
  unfold Library.Prefix
  rw [size]
  have first := FrameOccupancy.Composition.source_slot slot
  unfold args frame accept
  simp only [List.toList_toArray,List.singleton_append]
  apply List.ext_getElem
  · simp [Nat.min_eq_left fits]
  intro i bound inside
  have live : i < s.size := by simp only [List.length_take,Array.length_toList] at bound; omega
  cases i with
  | zero => simpa [getElem!_pos s 0 live] using first
  | succ k => simp [getElem!_pos s (k+1) live]

def publicStop (size : Nat) : Machine.Stop → Machine.Stop
  | .fault f => .fault f
  | .returned tag slots => .returned tag (slots.toList.take size).toArray

theorem published (h : Library.Prefix pub slots) : publicStop pub.size (.returned ok slots) = .returned ok pub := by
  unfold Library.Prefix at h
  simp [publicStop,h]

def Public (p : Checked) (q : CheckedProc) (oracle : Provider.Oracle σ) (x : Input) (n : Nat) (host : σ)
    (answer : Machine.Stop) (after : Memory) (final : σ) :=
  ∃ result, Provider.Execution p x.policy oracle (Machine.frame q (x.args n)) [] x.mem host result after final ∧
    publicStop (x.args n).size result = answer

def Input.given {b : Case} (x : Input) (kind : x.owner.kind = b.kind) (valid : x.owner.Well) (hit : x.read.isSome = b.present) : Given b :=
  ⟨x,⟨x.old,x.state,x.mem⟩,kind,valid,hit⟩

end Vive.Compiler.Correspondence.ResidentEdit
