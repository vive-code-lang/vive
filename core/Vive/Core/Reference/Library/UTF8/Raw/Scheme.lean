-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Raw.Slots
import Vive.Core.Reference.Library.UTF8.ASCII

/-! A successful packet advances the cursor by a positive
    number of complete bytes. A failed packet identifies the
    first malformed or truncated scalar of the whole input. -/
namespace Vive.Core.Reference.Library.UTF8.Raw

open Adapter
private def state (v : Cursor) (s : Slots) : Flow.Site Slots Memory :=
  ⟨loopPC,#[Bytes.view v.r.view,word v.i.toUInt64,none,none,none,s[5]!,word v.r.len.toUInt64,s[7]!,s[8]!,s[9]!],v.r.mem⟩
private theorem policy (v : Cursor) (s) : scheme.invariant.policy (node v s)=v.r.policy := by unfold node; split <;> rfl
private theorem result (v : Cursor) (s) : scheme.invariant.result (node v s)=out v := by unfold node; split <;> rfl
private theorem frame (v : Cursor) (s) : scheme.invariant.state (node v s)=state v s := by
  unfold node; split <;> rfl
private theorem cost (v : Cursor) (s) : scheme.invariant.potential (node v s)=v.room+1 := by unfold node; split <;> rfl
private def phase (k : Phase) :=
  ∀ x : Input k, ∀ s, scheme.invariant.progress ⟨k,x⟩ (env x).units ((dst k).destination true (env x) s)

private theorem initial (x : Input (.enter a)) : x.cur.expected=x.cur.r.answer := by
  simp [Cursor.expected,Cursor.data,Cursor.room,x.known.1,Request.answer]

private theorem bounded (r : Request) : (rounded r).toNat ≤ ASCII.stop r := by
  have le := UInt64.le_iff_toNat_le.mp (show rounded r ≤ (ASCII.stop r).toUInt64 from UInt64.and_le_left)
  rwa [UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (ASCII.limit r) r.sized)] at le

private theorem resume (r : Request) (prefix_ : i≤ASCII.stop r) (le : i≤r.len) :
    (Cursor.mk r i le).expected=r.answer := by
  have h : Clean r.data i := ASCII.clean (fun _ lt => ASCII.before (Nat.lt_of_lt_of_le lt prefix_))
  exact (h.resume le).symm

private theorem begins (x : Input (.enter a)) (s) (key : Slot) (i : Nat) (le : i≤ASCII.stop x.cur.r)
    (same : ((env x).withSaved s).value key=word i.toUInt64) :
    scheme.invariant.progress ⟨.enter a,x⟩ x.cur.r.len (.more ((mid key).eval ((env x).withSaved s))) := by
  let y : Cursor := ⟨x.cur.r,i,Nat.le_trans le (ASCII.limit _)⟩
  refine ⟨node y s,policy y s,?_,?_,?_⟩
  · rw [result]; change out y=out x.cur
    unfold out; rw [initial x,show y.expected=x.cur.r.answer from resume _ le _]
  · rw [frame]; unfold state
    change _ = (⟨loopPC,#[Bytes.view x.cur.r.view,((env x).withSaved s).value key,none,none,none,s[5]!,
      word x.cur.r.len.toUInt64,s[7]!,s[8]!,s[9]!],x.cur.r.mem⟩ : Flow.Site Slots Memory)
    rw [same]
  · rw [cost]; change x.cur.r.len+1+(y.room+1) ≤ x.cur.room+(x.cur.r.len+2)
    simp only [Cursor.room,y,x.known.1]; omega

private theorem complete : phase (.enter (.scan true)) := by
  intro x _
  have all : ASCII.stop x.cur.r = x.cur.r.len := eq_of_beq x.known.2.2.2
  let end_ : Cursor := ⟨x.cur.r,x.cur.r.len,Nat.le_refl _⟩
  have answer : end_.expected=x.cur.r.answer := resume _ (Nat.le_of_eq all.symm) _
  refine ⟨?_,?_⟩
  · change out x.cur = _
    unfold out; rw [initial x,←answer,end_.finish (Nat.sub_self _)]; rfl
  · change x.cur.r.len+1 ≤ x.cur.room+(x.cur.r.len+2); omega

private theorem enter (a : Start) : phase (.enter a) := by
  cases a with
  | short | mixed => exact fun x s => begins x s (.word (.lit 0)) 0 (Nat.zero_le _) rfl
  | scan full =>
    cases full with
    | false =>
      intro x s
      exact begins x s (reg .aligned) _ (bounded _) (congrArg word UInt64.ofNat_toNat.symm)
    | true => exact complete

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
  | enter a => exact enter a
  | stop => exact ends
  | visit b => cases b <;> first | exact invalid | exact valid_

end Vive.Core.Reference.Library.UTF8.Raw
