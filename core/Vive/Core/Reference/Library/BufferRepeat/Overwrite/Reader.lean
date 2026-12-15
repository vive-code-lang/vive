-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Overwrite.Body

namespace Vive.Core.Reference.Library.BufferRepeat.Overwrite
open Machine
variable {p : Checked} {q : CheckedProc} (h : Writes p q) (r : Request)

def Request.measured := r.slots r.live none none

include h in
private theorem Writes.start :
    run p r.policy q r.mem (fuel+2) 0 (entrySlots q (r.args r.live)) =
      run p r.policy q r.mem fuel (if r.stop < 2^64 then 2 else 8) r.measured := by
  let s := r.slots r.live none none none
  have sum : r.stop.toUInt64 = r.first + r.count := by simp [Request.stop,Request.start,Request.width]
  have add : runOp r.policy s r.mem (.bin .add 5 (.reg 1) (.reg 2)) = .ok ⟨true,r.measured,r.mem⟩ := by
    unfold Request.measured
    rw [sum]; rfl
  have ok : IR.Cmp.le.eval r.first r.stop.toUInt64 = decide (r.stop < 2^64) := by
    simpa only [Request.stop,Request.start,Request.width,UInt64.ofNat_toNat] using
      addition_fits r.first.toNat_lt r.count.toNat_lt
  have guard : runOp r.policy r.measured r.mem (.cmp .le (.reg 1) (.reg 5)) =
      .ok ⟨decide (r.stop < 2^64),r.measured,r.mem⟩ := by rw [←ok]; rfl
  have vacant : r.args r.live ++ Array.replicate 3 none = s := by
    apply Array.toList_inj.mp
    rw [Array.toList_append,Array.toList_replicate]
    rfl
  rw [entry_vacant_locals h.body.vacant,vacant]
  rw [step (h.body.site 0) add,if_pos rfl,step (h.body.site 1) guard]
  simp

include h in
private theorem Writes.fill (good : r.ok) :
    Returns p r.policy 2 ⟨q,6,r.slots r.source⟩ r.after true (r.args r.result) r.after := by
  let s := r.slots r.source
  have fits := Nat.lt_of_le_of_lt (of_decide_eq_true good).2 r.fit
  have fill : runOp r.policy s r.after (.fillRange 0 (some (.reg 1)) (.reg 4) 3) =
      .ok ⟨true,r.slots r.result,r.after⟩ := by
    rw [fillRange_at (cap:=r.cap) (live:=r.source) (a:=some r.first) (b:=r.stop.toUInt64) (v:=r.value)
      rfl rfl rfl rfl]
    dsimp only [Option.map]
    rw [UInt64.toNat_ofNat_of_lt' fits,r.filled good]
    rfl
  exact ⟨_,(step (h.body.site 6) fill).trans (ret (h.body.site 7)),r.publicSlots⟩

open Collection.Dense.Batch

include h in
private theorem Writes.trim (safe : r.stop < 2^64) (grow : r.trimmed) :
    Returns p r.policy (3*r.spec.units+12) ⟨q,5,r.slots r.live⟩ r.mem
      r.spec.ok r.spec.out r.spec.final := by
  let s := r.slots r.live
  let prep := r.prepare
  have pass : ([0,1,4].map fun i => s[i]!).toArray = prep.args r.live := rfl
  have restore (xs) : restoreArgs s [0,1,4] (prep.args xs) = r.slots xs := rfl
  have cut := h.prepare.cert.executes r.prepare
  simp only [Adapter.Call.runs,Prepare.Request.spec,Prepare.Request.units,r.prepared safe] at cut
  cases tag : r.ok <;> simp only [Request.spec,tag,Bool.false_eq_true,↓reduceIte] at cut ⊢
  · have stop : Returns p r.policy 1 ⟨q,8,s⟩ r.mem false (r.args r.live) r.mem :=
      ⟨s,ret (h.body.site 8),r.publicSlots⟩
    exact h.prepare.call (h.body.site 5) pass cut (Nat.le_refl 3) (restore r.live) stop
  · have rest := h.fill r tag
    simp only [Request.source,Request.after,if_pos grow] at rest ⊢
    have done := h.prepare.call (h.body.site 5) pass cut (Nat.le_refl 3) (restore prep.prefix_) rest
    refine done.extend ?_
    have size : r.live.size < r.start+r.width := grow
    have at_ := (of_decide_eq_true tag).1
    change 10+3*(r.live.size-r.start)+1+2 ≤ 3*r.width+12
    omega

include h in
private theorem Writes.storage (safe : r.stop < 2^64) :
    Returns p r.policy (3*r.spec.units+14) ⟨q,3,r.slots r.live none⟩ r.mem
      r.spec.ok r.spec.out r.spec.final := by
  let s := r.slots r.live none
  let t := r.slots r.live
  have fits : r.live.size < 2^64 := Nat.lt_of_le_of_lt r.valid r.fit
  have size : runOp r.policy s r.mem (.len 6 0) = .ok ⟨true,t,r.mem⟩ := rfl
  have cmp : runOp r.policy t r.mem (.cmp .lt (.reg 6) (.reg 5)) =
      .ok ⟨decide r.trimmed,t,r.mem⟩ := by
    unfold Request.trimmed
    rw [←cmp_lt fits safe]; rfl
  by_cases grow : r.trimmed
  · rw [decide_eq_true grow] at cmp
    exact ((h.trim r safe grow).before (step (h.body.site 4) cmp)).before (step (h.body.site 3) size)
  · rw [decide_eq_false grow] at cmp
    have good : r.ok := by
      apply decide_eq_true
      have := r.valid
      unfold Request.trimmed Request.stop at grow
      unfold Request.stop; omega
    have tail := h.fill r good
    simp only [Request.spec,good,↓reduceIte,Request.source,Request.after,if_neg grow] at tail ⊢
    exact ((tail.before (step (h.body.site 4) cmp)).before (step (h.body.site 3) size)).extend (by omega)

include h in
theorem Writes.executes : r.spec.runs p q (17+3*r.spec.units) := by
  have init := h.start r (fuel:=3*r.spec.units+15)
  by_cases safe : r.stop < 2^64
  · rw [if_pos safe] at init
    have end_ : runOp r.policy r.measured r.mem (.set 4 (.reg 5)) =
        .ok ⟨true,r.slots r.live none,r.mem⟩ := rfl
    exact (((h.storage r safe).before (step (h.body.site 2) end_)).before init).extend (by omega)
  · rw [if_neg safe] at init
    have no : r.ok = false := by
      apply decide_eq_false
      have := r.fit
      omega
    simp only [Adapter.Call.runs,Request.spec,no,Bool.false_eq_true,↓reduceIte] at init ⊢
    exact ⟨r.measured,init.trans (ret (h.body.site 8)),r.publicSlots⟩

def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation Request.spec p q) := do
  let h ← Writes.read? p q
  return ⟨⟨17,3⟩,h.executes⟩
end Vive.Core.Reference.Library.BufferRepeat.Overwrite
