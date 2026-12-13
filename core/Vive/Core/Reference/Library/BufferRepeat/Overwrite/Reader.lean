-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Overwrite.Route

namespace Vive.Core.Reference.Library.BufferRepeat.Overwrite
open Machine
variable {p : Checked} {q : CheckedProc} {w : Bool} (h : Writes p q w) (r : Request w)
local notation "plan" => Plan.layout r h.stride

def Request.measured := ({sum := word r.stop.toUInt64} : Vars).slots r r.live

include h in
private theorem Writes.start :
    run p r.policy q r.mem (fuel+2) 0 (entrySlots q (r.args r.live)) =
      run p r.policy q r.mem fuel (if r.stop < 2^64 then 2 else 52) r.measured := by
  let s := ({} : Vars).slots r r.live
  have sum : r.stop.toUInt64 = r.first + r.count := by simp [Request.stop,Request.start,Request.width]
  have add : runOp r.policy s r.mem (.bin .add 5 (.reg 1) (.reg 2)) = .ok ⟨true,r.measured,r.mem⟩ := by
    unfold Request.measured
    rw [sum]; rfl
  have ok : IR.Cmp.le.eval r.first r.stop.toUInt64 = decide (r.stop < 2^64) := by
    simpa only [Request.stop,Request.start,Request.width,UInt64.ofNat_toNat] using
      addition_fits r.first.toNat_lt r.count.toNat_lt
  have guard : runOp r.policy r.measured r.mem (.cmp .le (.reg 1) (.reg 5)) =
      .ok ⟨decide (r.stop < 2^64),r.measured,r.mem⟩ := by rw [←ok]; rfl
  have vacant : r.args r.live ++ Array.replicate 27 none = s := by
    apply Array.toList_inj.mp
    rw [Array.toList_append,Array.toList_replicate]
    rfl
  rw [entry_vacant_locals h.body.vacant,vacant]
  rw [step (h.body.site 0) add,if_pos rfl,step (h.body.site 1) guard]
  simp

private theorem Writes.measure :
    let v : Vars := {stride := word h.stride}
    run p r.policy q r.mem (fuel+3) 2 r.measured =
      run p r.policy q r.mem fuel 5 (r.sized plan v) := by
  let x : Vars := {sum := word r.stop.toUInt64, past := word r.stop.toUInt64}
  let y := {x with stride := word h.stride}
  let s := x.slots r r.live
  let t := y.slots r r.live
  let u := r.sized plan {stride := word h.stride}
  have end_ : runOp r.policy r.measured r.mem (.set 4 (.reg 5)) = .ok ⟨true,s,r.mem⟩ := rfl
  have bytes : runOp r.policy s r.mem (.set 7 (.lit h.stride)) = .ok ⟨true,t,r.mem⟩ := rfl
  have size : runOp r.policy t r.mem (.select .lt 6 (.lit 1) (.reg 7) (.reg 7) (.lit 1)) = .ok ⟨true,u,r.mem⟩ :=
    positive (x:=h.stride) rfl
  exact (step (h.body.site 2) end_).trans ((step (h.body.site 3) bytes).trans (step (h.body.site 4) size))

include h in
theorem Writes.executes : r.spec.runs p q (42+15*r.spec.units) := by
  have init := h.start r (fuel:=15*r.spec.units+40)
  by_cases safe : r.stop < 2^64
  · rw [if_pos safe] at init
    have tail := h.choose r {stride := word h.stride} safe
    exact ((tail.before (h.measure r)).before init).extend (by omega)
  · rw [if_neg safe] at init
    have no : r.ok = false := by
      apply decide_eq_false
      have := r.fit
      omega
    simp only [Adapter.Call.runs,Request.spec,no,Bool.false_eq_true,↓reduceIte] at init ⊢
    exact ⟨r.measured,init.trans (ret (h.body.site 52)),r.publicSlots _⟩

def read? [DecidableEq Instr] (w : Bool) (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation (Request.spec (w:=w)) p q) := do
  let h ← Writes.read? p q w
  return ⟨⟨42,15⟩,h.executes⟩
end Vive.Core.Reference.Library.BufferRepeat.Overwrite
