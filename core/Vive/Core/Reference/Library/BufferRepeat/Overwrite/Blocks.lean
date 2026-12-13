-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Overwrite.Step

namespace Vive.Core.Reference.Library.BufferRepeat.Overwrite
open Machine
variable {p : Checked} {q : CheckedProc} {w : Bool} (h : Writes p q w) (r : Request w) (a : Plan)
include h

theorem Writes.blocks (v : Vars) (k : Nat) (good : r.ok) (started : 0 < k) (inside : k ≤ r.width) :
    Returns p r.policy (12*(r.width-k)+2) ⟨q,38,r.header a v k⟩ r.after true (r.args r.result) r.after := by
  by_cases left : k < r.width
  · let n := chunk a k r.width
    obtain ⟨pos,_,last⟩ := fits_chunk a started left
    have tail := Writes.blocks (r.lap a v k) (k+n) good (by omega) last
    have lap := h.portion (fuel:=12*(r.width-(k+n))+2) r a v good started left
    refine ((tail.before lap).before (h.count r a v good left)).extend ?_
    split <;> omega
  · have full : k = r.width := by omega
    subst k
    let s := r.header a v r.width
    have test := r.test good inside inside
    rw [decide_eq_false (Nat.lt_irrefl _)] at test
    have cmp : runOp r.policy s r.after (.cmp .lt (.reg 12) (.reg 4)) = .ok ⟨false,s,r.after⟩ := by
      rw [←test]; rfl
    rw [Nat.sub_self,←r.complete]
    exact ⟨s,(step (h.body.site 38) cmp).trans (ret (h.body.site 51)),r.publicSlots _⟩
termination_by r.width-k
decreasing_by omega

private theorem Writes.span (v : Vars) (nz : a.size ≠ 0) :
    let t := {v with quantum := word (16384 / a.size), residue := word (16384 % a.size)}
    run p r.policy q r.after (fuel+2) 36 (r.slots a v k (r.pattern k)) =
      run p r.policy q r.after fuel 38 (r.header a t k) := by
  let t := {v with quantum := word (16384 / a.size), residue := word (16384 % a.size)}
  let s := fun f => r.slots a f k (r.pattern k)
  have area : runOp r.policy (s v) r.after (.divmod 23 24 (.lit 16384) (.reg 6)) = .ok ⟨true,s t,r.after⟩ :=
    divide (x:=a.size) rfl nz
  have cap : runOp r.policy (s t) r.after (.select .lt 22 (.lit 1) (.reg 23) (.reg 23) (.lit 1)) =
      .ok ⟨true,r.header a t k,r.after⟩ := by
    rw [Request.header,Plan.span,show (unit (16384 / a.size)).toNat.toUInt64 = unit (16384 / a.size) by simp]
    exact positive (x:=16384/a.size) rfl
  exact (step (h.body.site 36) area).trans (step (h.body.site 37) cap)

theorem Writes.finish (v : Vars) (good : r.ok) :
    let b := Plan.layout r h.stride
    Returns p r.policy (12*(r.width-b.initial)+5) ⟨q,34,r.slots b v b.initial (r.pattern b.initial)⟩
      r.after true (r.args r.result) r.after := by
  let b := Plan.layout r h.stride
  let k := b.initial
  let s := r.slots b v k (r.pattern k)
  have flag : runOp r.policy s r.after (.cmp .eq (.reg 9) (.lit 0)) =
      .ok ⟨!b.direct,s,r.after⟩ := by
    rw [←b.zero_flag]; rfl
  obtain ⟨upper,start⟩ := Plan.bounds r h.stride
  change k ≤ r.width at upper
  change (if b.direct then k=r.width else 0<k) at start
  change Returns p r.policy (12*(r.width-k)+5) ⟨q,34,s⟩ r.after true (r.args r.result) r.after
  by_cases direct : b.direct
  · simp only [direct,↓reduceIte,Bool.not_true] at start flag
    have filled : r.pattern k = r.result := by rw [start,r.complete]
    rw [←filled]
    have done : Returns p r.policy 2 ⟨q,34,s⟩ r.after true (r.args (r.pattern k)) r.after :=
      ⟨s,(step (h.body.site 34) flag).trans (ret (h.body.site 35)),r.publicSlots _⟩
    exact done.extend (by omega)
  · simp only [Bool.eq_false_iff.mpr direct,Bool.false_eq_true,↓reduceIte,Bool.not_false] at start flag
    let next := {v with quantum := word (16384 / b.size), residue := word (16384 % b.size)}
    have tail := h.blocks r b next k good start upper
    exact (tail.before (h.span r b v (unit_ne h.stride))).before (step (h.body.site 34) flag)

end Vive.Core.Reference.Library.BufferRepeat.Overwrite
