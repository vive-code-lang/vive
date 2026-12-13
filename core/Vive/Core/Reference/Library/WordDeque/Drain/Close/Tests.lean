-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Drain.Close.Slots
import Vive.Core.Reference.Library.WordDeque.Drain.Bounds

/-! Relate the selected endpoint, width and side guards to the
    drain’s abstract path and remaining number of moves. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Drain.Close
open Adapter

private theorem ended (x : Input α (.start k)) :
    IR.Cmp.eq.eval x.val.d.unread.first.toUInt64 x.val.d.unread.stop.toUInt64 = decide (k ≠ .busy) := by
  rw [equals x.val.valid.front_fit x.val.valid.back_fit]
  have h := holds x.property
  simp only [x.val.valid.empty]
  cases k
  · have active : x.val.d.active := h; simp [active]
  · simp [h.1]
  · simp [h.empty]

private theorem width (x : Input α (.start k)) (ok : k ≠ .busy) :
    IR.Cmp.eq.eval x.val.d.width.toUInt64 0 = decide (k = .same) := by
  have cap := x.val.valid.stop_fit
  have size := x.val.valid.span
  rw [isZero (by omega)]
  have h := holds x.property
  cases k
  · contradiction
  · simp [h.2]
  · simp [Nat.ne_of_gt h.width]

private theorem shorter_ (x : Before α s b) :
    IR.Cmp.lt.eval x.val.d.selected.first.toUInt64 x.val.d.excess.toUInt64 = decide (s = .front) := by
  rw [cmp_lt x.val.valid.first_fit x.val.valid.excess_fit]
  have eq := (going x).side
  have cond : x.val.d.selected.first < x.val.d.excess ↔ s = .front := by
    have dir (d : Cursor α) : d.selected.first < d.excess ↔ d.side = .front := by
      by_cases h : d.selected.first < d.excess <;> simp [Cursor.side,h]
    rw [dir,eq]
  simp only [cond]

private theorem direct (x : Before α s b) :
    IR.Cmp.eq.eval ((old s b x).scalar (sizeKey s)) 0 = !b := by
  have size : count x.val.d s < 2^64 := by
    cases s
    · exact x.val.valid.first_fit
    · rw [suffix x.val.valid]; exact x.val.valid.excess_fit
  rw [amount,isZero size]
  cases b
  · simp [(going x).no]
  · simp [Nat.ne_of_gt (going x).yes]

theorem Trip.fit (t : Trip α s) : t.count < 2^64 := by
  have a : t.k ≤ t.v.len := t.bound
  have b := t.valid.length
  cases s <;> simp only [Trip.count,left] <;> omega
private theorem endLoop (x : Input α (.loop s b)) :
    IR.Cmp.eq.eval (x.val.count-1).toUInt64 0 = !b := by
  rw [isZero (Nat.lt_of_le_of_lt (Nat.sub_le ..) x.val.fit)]
  cases b
  · simp [last x.property]
  · have a := more x.property
    simp; omega

def compare (k : Phase) (op : IR.Cmp) (a b : Number Mark) : Option (Comparison (env (α:=α) k) op a b) :=
  match k,op,a,b with
  | .start t,.eq,.ref .front,.ref .back => some ⟨decide (t ≠ .busy),ended⟩
  | .start t,.eq,.ref .width,.lit n =>
    if h : n = 0 ∧ t ≠ .busy then
      some ⟨decide (t = .same),fun x => by obtain ⟨rfl,ok⟩ := h; exact width x ok⟩ else none
  | .start (.travel s _),.lt,.ref .first,.ref .suffix => some ⟨decide (s = .front),shorter_⟩
  | .start (.travel s q),.eq,.ref a,.lit n =>
    if h : a = sizeKey s ∧ n=0 then some ⟨!q,fun x => by obtain ⟨rfl,rfl⟩ := h; exact direct x⟩ else none
  | .loop _ q,.eq,.ref .sub,.lit n => if h : n=0 then some ⟨!q,fun x => by subst n; exact endLoop x⟩ else none
  | _,_,_,_ => none

private theorem length (x : Before α s b) :
    x.val.d.count.toUInt64-x.val.d.selected.first.toUInt64 = x.val.d.excess.toUInt64 := by
  have h : x.val.d.count=x.val.d.base.len := x.val.valid.count_empty (going x).empty
  rw [h,x.val.valid.survivors,word_sub (by omega),Nat.add_sub_cancel_left]
private theorem stride_ (x : Before α .front b) :
    x.val.d.v.cap.toUInt64-1 = (x.val.d.v.cap-1).toUInt64 := by
  have bound := x.val.valid.space
  have pos := (going x).width
  change x.val.d.base.len+x.val.d.width ≤ x.val.d.v.cap at bound
  exact word_sub (show 1 ≤ x.val.d.v.cap by omega)

def calculate (k : Phase) (f : IR.Bin) (a b : Number Mark) : Option (Calculation (env (α:=α) k) f a b) :=
  match k,f,a,b with
  | .start _,.sub,.ref .stop,.ref .first => some ⟨.ref .width,fun x => word_sub x.val.valid.selected.order⟩
  | .start (.travel ..),.sub,.ref .len,.ref .first => some ⟨.ref .suffix,length⟩
  | .start _,.add,.ref .head,.ref .first => some ⟨.ref .start,fun _ => (UInt64.ofNat_add ..).symm⟩
  | .start (.travel .front _),.add,.ref .head,.ref .width => some ⟨.ref .sum,fun _ => (UInt64.ofNat_add ..).symm⟩
  | .start (.travel .front _),.add,.ref .addSrc,.ref .width => some ⟨.ref .addDst,fun _ => rfl⟩
  | .start (.travel .front _),.sub,.ref .start,.lit n =>
    if h : n=1 then some ⟨.ref .addSrc,fun _ => by subst n; rfl⟩ else none
  | .start (.travel .front _),.sub,.ref .cap,.lit n =>
    if h : n=1 then some ⟨.ref .stride,fun x => by subst n; exact stride_ x⟩ else none
  | .start (.travel .back _),.add,.ref .head,.ref .stop => some ⟨.ref .addSrc,fun _ => (UInt64.ofNat_add ..).symm⟩
  | .loop ..,.add,.ref .src,.ref .stride => some ⟨.ref .addSrc,fun _ => (UInt64.ofNat_add ..).symm⟩
  | .loop ..,.add,.ref .dst,.ref .stride => some ⟨.ref .addDst,fun _ => (UInt64.ofNat_add ..).symm⟩
  | .loop ..,.sub,.ref .count,.lit n =>
    if h : n=1 then some ⟨.ref .sub,fun x => by subst n; exact word_sub x.val.active⟩ else none
  | _,_,_,_ => none

end Drain.Close

end Vive.Core.Reference.Library.WordDeque
