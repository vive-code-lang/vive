-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Raw.Slots

/-! A successful packet advances the cursor by a positive
    number of complete bytes. A failed packet identifies the
    first malformed or truncated scalar of the whole input. -/
namespace Vive.Core.Reference.Library.UTF8.Raw

open Adapter
private def state (v : Cursor) (s : Slots) : Flow.Site Slots Memory :=
  ⟨2,#[Bytes.view v.r.view,word v.i.toUInt64,none,none,none,word v.r.len.toUInt64,s[6]!],v.r.mem⟩
private theorem policy (v : Cursor) (s) : scheme.invariant.policy (node v s)=v.r.policy := by unfold node; split <;> rfl
private theorem result (v : Cursor) (s) : scheme.invariant.result (node v s)=out v := by unfold node; split <;> rfl
private theorem frame (v : Cursor) (s) : scheme.invariant.state (node v s)=state v s := by
  unfold node; split <;> rfl
private theorem cost (v : Cursor) (s) : scheme.invariant.potential (node v s)=v.room+1 := by unfold node; split <;> rfl
private def phase (k : Phase) :=
  ∀ x : Input k, ∀ s, scheme.invariant.progress ⟨k,x⟩ 0 ((dst k).destination true (env x) s)

private theorem begins : phase .enter := by
  intro x s
  refine ⟨node x.cur s,policy ..,result ..,?_,?_⟩
  · rw [frame]; unfold state
    have e : x.cur.i=0 := x.known
    rw [e]; rfl
  · rw [cost]; change 1+(x.cur.room+1) ≤ x.cur.room+2; omega

private theorem ends : phase .stop := by
  intro x _
  refine ⟨?_,Nat.le_add_left ..⟩
  change out x.cur = _
  unfold out; rw [x.cur.finish x.known]; rfl

private theorem valid_ : phase (.visit true) := by
  intro x s
  let y := x.cur.resume x.known.1 x.ok
  have ⟨same,lt⟩ : y.expected=x.cur.expected ∧ y.room<x.cur.room := x.cur.advanced ..
  change y.room < x.cur.room at lt
  refine ⟨node y s,policy y s,?_,frame y s,?_⟩
  · rw [result,out,same]; rfl
  · rw [cost]; change 1+(y.room+1) ≤ x.cur.room+1; omega

private theorem invalid : phase (.visit false) := by
  intro x _
  refine ⟨?_,Nat.le_add_left ..⟩
  change out x.cur = _
  unfold out; rw [x.cur.failed x.known.1 x.bad]
  let v := x.cur.consume
  change (Flow.End.mk (validated (advance x.cur.i v)) (form x.cur.r (advance x.cur.i v)) _) =
    ⟨false,#[Bytes.view x.cur.r.view,word (x.cur.i+v.used).toUInt64,word (v.error.getD 0).toUInt64],x.cur.r.mem⟩
  have h : v.error ≠ none := x.bad
  cases e : v.error
  · contradiction
  · simp [validated,advance,form,err,e,word]

theorem sound : scheme.soundFor true := by
  intro k
  cases k with
  | enter => exact begins
  | stop => exact ends
  | visit b => cases b <;> first | exact invalid | exact valid_

end Vive.Core.Reference.Library.UTF8.Raw
