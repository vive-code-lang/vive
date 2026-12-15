-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Overwrite.Step

namespace Vive.Core.Reference.Library.BufferRepeat.Overwrite
open Machine
variable {p : Checked} {q : CheckedProc} {w : Bool} (h : Writes p q w) (r : Request w) (a : Plan)
include h

theorem Writes.blocks (v : Vars) (k : Nat) (good : r.ok) (started : k < r.width → 0 < k) (inside : k ≤ r.width) :
    Returns p r.policy (12*(r.width-k)+2) ⟨q,31,r.header a v k⟩ r.after true (r.args r.result) r.after := by
  by_cases left : k < r.width
  · specialize started left
    let n := chunk a k r.width
    obtain ⟨pos,_,last⟩ := fits_chunk a started left
    have tail := Writes.blocks (r.lap a v k) (k+n) good (fun _ => by omega) last
    have lap := h.portion (fuel:=12*(r.width-(k+n))+2) r a v good started left
    refine ((tail.before lap).before (h.count r a v good left)).extend ?_
    split <;> omega
  · have full : k = r.width := by omega
    subst k
    let s := r.header a v r.width
    have test := r.test good inside inside
    rw [decide_eq_false (Nat.lt_irrefl _)] at test
    have cmp : runOp r.policy s r.after (.cmp .lt (.reg 8) (.reg 4)) = .ok ⟨false,s,r.after⟩ := by
      rw [←test]; rfl
    rw [Nat.sub_self,←r.complete]
    exact ⟨s,(step (h.body.site 31) cmp).trans (ret (h.body.site 44)),r.publicSlots _⟩
termination_by r.width-k
decreasing_by omega

private theorem Writes.span (v : Vars) (nz : a.size ≠ 0) :
    let t := {v with quantum := word (16384 / a.size), remainder := word (16384 % a.size)}
    run p r.policy q r.after (fuel+2) 29 (r.slots a v k (r.pattern k)) =
      run p r.policy q r.after fuel 31 (r.header a t k) := by
  let t := {v with quantum := word (16384 / a.size), remainder := word (16384 % a.size)}
  let s := fun f => r.slots a f k (r.pattern k)
  have area : runOp r.policy (s v) r.after (.divmod 19 26 (.lit 16384) (.reg 6)) = .ok ⟨true,s t,r.after⟩ :=
    divide (x:=a.size) rfl nz
  have cap : runOp r.policy (s t) r.after (.select .lt 18 (.lit 1) (.reg 19) (.reg 19) (.lit 1)) =
      .ok ⟨true,r.header a t k,r.after⟩ := by
    rw [Request.header,Plan.span,show (unit (16384 / a.size)).toNat.toUInt64 = unit (16384 / a.size) by simp]
    exact positive (x:=16384/a.size) rfl
  exact (step (h.body.site 29) area).trans (step (h.body.site 30) cap)

theorem Writes.finish (v : Vars) (good : r.ok) :
    let b := Plan.layout r h.stride
    Returns p r.policy (12*(r.width-b.initial)+4) ⟨q,29,r.slots b v b.initial (r.pattern b.initial)⟩
      r.after true (r.args r.result) r.after := by
  let b := Plan.layout r h.stride
  let next := {v with quantum := word (16384 / b.size), remainder := word (16384 % b.size)}
  obtain ⟨upper,start⟩ := Plan.bounds r h.stride
  have ready : b.initial < r.width → 0 < b.initial := by
    change (if b.direct then b.initial=r.width else 0<b.initial) at start
    split at start <;> omega
  exact (h.blocks r b next b.initial good ready upper).before (h.span r b v (unit_ne h.stride))

end Vive.Core.Reference.Library.BufferRepeat.Overwrite
