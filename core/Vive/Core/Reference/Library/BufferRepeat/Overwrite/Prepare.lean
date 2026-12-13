-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Overwrite.Replace

namespace Vive.Core.Reference.Library.BufferRepeat.Overwrite
open Machine
variable {p : Checked} {q : CheckedProc} {w : Bool} (h : Writes p q w) (r : Request w)
local notation "plan" => Plan.layout r h.stride
local notation "len" => Plan.initial plan

private theorem Writes.extendSeed (v : Vars) (good : r.ok) (grow : r.trimmed) :
    Returns p r.policy (12*r.width+12) ⟨q,23,r.slots plan v len (r.pattern 0)⟩ r.after true (r.args r.result) r.after := by
  let i := len
  let n := r.dest i
  let xs := r.pattern 0
  let ys := r.pattern i
  have max_ : i ≤ r.width := (Plan.bounds r h.stride).1
  have offset : n.toNat = r.start+i := r.offset good max_
  have size_ : xs.size = r.start := by rw [show xs = r.pattern 0 from rfl,r.size good (Nat.zero_le _),if_pos grow]; rfl
  have cap : r.start+r.width ≤ r.cap := (of_decide_eq_true good).2
  have amount : n.toNat-xs.size = i := by omega
  have put : xs ++ (List.replicate i r.value).toArray = ys := by
    simp [xs,ys,Request.pattern,Request.tail,grow]
  have extended := Fill.Worker.fills (p:=p) (policy:=r.policy) (m:=r.after) (xs:=xs) (n:=n)
    h.extend.cert.down r.seed r.fit (by omega) (by omega)
  rw [amount,put] at extended
  let s := r.slots plan v i xs
  let t := r.slots plan v i ys
  have site : q.code[23]? = some (.step (.call h.extend.name [] [0,12,3] []) 24 52) := h.body.site 23
  have pass : ([0,12,3].map fun j => s[j]!).toArray = Fill.args r.cap xs n r.value := rfl
  have restore : restoreArgs s [0,12,3] (Fill.args r.cap ys n r.value) = t := rfl
  have tail := (h.finish r v good).before (jump (h.body.site 24))
  have done := h.extend.call site pass extended (Nat.le_refl 3) restore tail
  exact done.extend (by omega)

private theorem Writes.atEnd (good : r.ok) :
    IR.Cmp.lt.eval (r.pattern 0).size.toUInt64 (r.dest len) = decide r.trimmed := by
  obtain ⟨bound,pos⟩ := Plan.bounds r h.stride
  have extent := r.size good (Nat.zero_le _)
  have fits : (r.pattern 0).size < 2^64 := by
    have := r.first.toNat_lt
    have := r.valid
    have := r.fit
    simp only [Request.start] at extent
    split at extent <;> omega
  have used := (of_decide_eq_true good).1
  rw [Request.dest,cmp_lt fits (r.fits good bound)]
  by_cases grow : r.trimmed
  · rw [if_pos grow] at extent
    have old : r.live.size < r.start+r.width := grow
    have fits : (r.pattern 0).size < r.start+len := by split at pos <;> omega
    rw [decide_eq_true fits,decide_eq_true grow]
  · rw [if_neg grow] at extent
    have old : r.start+r.width ≤ r.live.size := Nat.le_of_not_gt grow
    rw [decide_eq_false (show ¬(r.pattern 0).size < r.start+len by omega),decide_eq_false grow]

theorem Writes.seeded (v : Vars) (good : r.ok) :
    Returns p r.policy (12*r.width+14) ⟨q,21,r.slots plan v len (r.pattern 0)⟩ r.after true (r.args r.result) r.after := by
  let u := {v with current := word (r.pattern 0).size.toUInt64}
  let s := r.slots plan v len (r.pattern 0)
  let t := r.slots plan u len (r.pattern 0)
  have size : runOp r.policy s r.after (.len 17 0) = .ok ⟨true,t,r.after⟩ := rfl
  have cmp : runOp r.policy t r.after (.cmp .lt (.reg 17) (.reg 12)) =
      .ok ⟨decide r.trimmed,t,r.after⟩ := by rw [←h.atEnd r good]; rfl
  by_cases more : r.trimmed
  · rw [decide_eq_true more] at cmp
    exact ((h.extendSeed r u good more).before (step (h.body.site 22) cmp)).before (step (h.body.site 21) size)
  · rw [decide_eq_false more] at cmp
    exact (((h.inside r u good more).before (step (h.body.site 22) cmp)).before (step (h.body.site 21) size)).extend (by omega)

open Collection.Dense.Batch

private theorem Writes.trim (v : Vars) (safe : r.stop < 2^64) (grow : r.trimmed) :
    Returns p r.policy (15*r.spec.units+25) ⟨q,20,r.slots plan v len r.live⟩ r.mem
      r.spec.ok r.spec.out r.spec.final := by
  let work := fun xs => r.slots plan v len xs
  let s := work r.live
  let prep := r.prepare
  have site : q.code[20]? = some (.step (.call h.prepare.name [] [0,1,4] []) 21 52) := h.body.site 20
  have pass : ([0,1,4].map fun i => s[i]!).toArray = prep.args r.live := rfl
  have restore (xs) : restoreArgs s [0,1,4] (prep.args xs) = work xs := rfl
  have cut := h.prepare.cert.executes r.prepare
  simp only [Adapter.Call.runs,Prepare.Request.spec,Prepare.Request.units,r.prepared safe] at cut
  cases tag : r.ok <;> simp only [Request.spec,tag,Bool.false_eq_true,↓reduceIte] at cut ⊢
  · have stop : Returns p r.policy 1 ⟨q,52,s⟩ r.mem false (r.args r.live) r.mem :=
      ⟨s,ret (h.body.site 52),r.publicSlots _⟩
    have done := h.prepare.call site pass cut (Nat.le_refl 3) (restore r.live) stop
    exact done.extend (by omega)
  · have first : r.pattern 0 = prep.prefix_ := by rw [r.zero,if_pos grow]
    have now : r.after = r.prepare.after := if_pos grow
    have rest := h.seeded r v tag
    rw [first,now] at rest
    rw [now]
    have done := h.prepare.call site pass cut (Nat.le_refl 3) (restore prep.prefix_) rest
    refine done.extend ?_
    have size : r.live.size < r.start+r.width := grow
    change 10+3*(r.live.size-r.start)+1+(12*r.width+14) ≤ 15*r.width+25
    omega

theorem Writes.storage (v : Vars) (safe : r.stop < 2^64) :
    Returns p r.policy (15*r.spec.units+27) ⟨q,18,r.slots plan v len r.live⟩ r.mem
      r.spec.ok r.spec.out r.spec.final := by
  let next := {v with length := word r.live.size.toUInt64}
  let s := r.slots plan v len r.live
  let t := r.slots plan next len r.live
  have fits : r.live.size < 2^64 := Nat.lt_of_le_of_lt r.valid r.fit
  have size : runOp r.policy s r.mem (.len 16 0) = .ok ⟨true,t,r.mem⟩ := rfl
  have cmp : runOp r.policy t r.mem (.cmp .lt (.reg 16) (.reg 5)) =
      .ok ⟨decide r.trimmed,t,r.mem⟩ := by
    unfold Request.trimmed
    rw [←cmp_lt fits safe]; rfl
  by_cases grow : r.trimmed
  · rw [decide_eq_true grow] at cmp
    exact ((h.trim r next safe grow).before (step (h.body.site 19) cmp)).before (step (h.body.site 18) size)
  · rw [decide_eq_false grow] at cmp
    have good : r.ok := by
      apply decide_eq_true
      have := r.valid
      unfold Request.trimmed Request.stop at grow
      unfold Request.stop; omega
    have initial : r.pattern 0 = r.live := r.zero.trans (if_neg grow)
    have after : r.after = r.mem := if_neg grow
    have tail := h.seeded r next good
    rw [initial,after] at tail
    simp only [Request.spec,good,↓reduceIte,after]
    exact ((tail.before (step (h.body.site 19) cmp)).before (step (h.body.site 18) size)).extend (by omega)
end Vive.Core.Reference.Library.BufferRepeat.Overwrite
