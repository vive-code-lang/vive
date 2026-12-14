-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Rotate.Move

/-! Translate the selected rotation’s guards to the logical count,
    occupancy and physical endpoint conditions. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Rotate
open Adapter

variable {q d : Operation}
private abbrev Before (α : Type) [Resident α] (q : Operation) (e : Route) := Input α q (.start e)

private theorem enabled_ (x : Before α q e) : IR.Cmp.le.eval x.val.a x.val.deq.len.toUInt64 = decide (e ≠ .invalid) := by
  have val : x.val.a.toNat ≤ x.val.deq.len ↔ e ≠ .invalid := enters x.property
  simpa [val] using cmp_le x.val.a.toNat_lt x.val.valid.length

private theorem empty (x : Before α q e) : IR.Cmp.eq.eval x.val.a 0 = decide (e = .skip) := by
  have test : n x.val = 0 ↔ e = .skip := by
    have h := holds x.property
    cases e
    · change ¬n x.val ≤ x.val.deq.len at h; simp; omega
    · simp [h.2]
    · simp [h.2.1]
    · simp [h.2.1]
  have z := isZero x.val.a.toNat_lt
  change IR.Cmp.eq.eval _ _ = decide (n x.val = 0) at z
  simpa only [UInt64.ofNat_toNat,test] using z

private theorem full_ (x : Before α q e) (ok : e ≠ .invalid ∧ e ≠ .skip) :
    IR.Cmp.eq.eval x.val.deq.cap.toUInt64 x.val.deq.len.toUInt64 = decide (e = .full) := by
  rw [equals x.val.valid.word x.val.valid.length]
  have h := holds x.property
  cases e
  · simp at ok
  · simp at ok
  · simp [h.2.2]
  · have spare := h.2.2.1
    simp; omega

private theorem choose (x : Before α q (.sparse d far)) :
    let e := env q (.start (.sparse d far)) x
    IR.Cmp.le.eval (e.scalar (selected q .left)) (e.scalar (selected q .right)) = decide (d = .left) := by
  obtain ⟨le,_,_,result⟩ := holds x.property
  have fit (s : Operation) : amount q x.val s < 2^64 := Nat.lt_of_le_of_lt (amount_le le) x.val.valid.length
  dsimp only
  rw [selected_val,selected_val]
  change IR.Cmp.le.eval (amount q x.val .left).toUInt64 (amount q x.val .right).toUInt64 = _
  rw [cmp_le (fit .left) (fit .right)]
  change decide (short q x.val) = _
  simp only [←result]

private theorem near (x : Before α q (.sparse d far)) (s : Operation) (test : s=d ∨ far=true) :
    IR.Cmp.lt.eval ((env q _ x).scalar (selected q s)) 12 = !far := by
  have ok := (holds x.property).1
  have bound := large x.property
  have fit : amount q x.val s < 2^64 := Nat.lt_of_le_of_lt (amount_le ok) x.val.valid.length
  rw [selected_val]
  change IR.Cmp.lt.eval (amount q x.val s).toUInt64 (12 : Nat).toUInt64 = _
  rw [cmp_lt fit (by decide)]
  cases far
  · have close := of_decide_eq_false bound
    have : s=d := test.resolve_right (by decide)
    subst s
    rw [chosen x.property] at close
    simp;omega
  · have lower := of_decide_eq_true bound
    cases s <;> simp <;> omega

private theorem done (x : Input α q (.loop d e)) : IR.Cmp.eq.eval x.val.k.toUInt64 0 = decide (e = .stop) := by
  have fit : x.val.k < 2^64 := Nat.lt_of_le_of_lt x.val.fits x.val.r.valid.length
  rw [isZero fit]
  cases e
  · simp [stopped _ x.property]
  · simp [(active _ x.property).1]

private theorem forward (x : Current α q .left w) :
    IR.Cmp.eq.eval (x.val.r.deq.head+1).toUInt64 x.val.r.deq.cap.toUInt64 = w := by
  have cap := x.val.spare
  exact (equals (x.val.r.valid.add (by omega)) x.val.r.valid.word).trans (active _ x.property).2
private theorem backward (x : Current α q .right w) : IR.Cmp.eq.eval x.val.r.deq.head.toUInt64 0 = w :=
  (isZero (x.val.r.valid.add (Nat.zero_le _))).trans (active _ x.property).2

def compare (q : Operation) (k : Phase) (f : IR.Cmp) (a b : Number Mark) :
    Option (Comparison (env (α:=α) q k) f a b) := match k,f,a,b with
  | .start e,.le,.ref .input,.ref .len => some ⟨decide (e ≠ .invalid),enabled_⟩
  | .start e,.eq,.ref .input,.lit n => if h : n = 0 then some ⟨decide (e = .skip),fun x => by subst n; exact empty x⟩ else none
  | .start e,.eq,.ref .cap,.ref .len => if h : e ≠ .invalid ∧ e ≠ .skip then some ⟨decide (e = .full),fun x => full_ x h⟩ else none
  | .start (.sparse d far),.le,.ref a,.ref b =>
    if h : a = selected q .left ∧ b = selected q .right then
      some ⟨decide (d = .left),fun x => by obtain ⟨rfl,rfl⟩ := h; exact choose x⟩ else none
  | .start (.sparse d far),.lt,.ref a,.lit n =>
    if h : n=12 ∧ (a=selected q d ∨ (a=selected q .right ∧ far=true)) then
      some ⟨!far,fun x => by
        obtain ⟨rfl,h | ⟨h,lower⟩⟩ := h <;> subst a
        · exact near x d (.inl rfl)
        · exact near x .right (.inr lower)⟩ else none
  | .loop _ e,.eq,.ref .count,.lit n => if h : n = 0 then some ⟨decide (e = .stop),fun x => by subst n; exact done x⟩ else none
  | .loop .left (.step w),.eq,.ref .inc,.ref .cap => some ⟨w,forward⟩
  | .loop .right (.step w),.eq,.ref .head,.lit n => if h : n = 0 then some ⟨w,fun x => by subst n; exact backward x⟩ else none
  | _,_,_,_ => none

private theorem sub (x : Before α q e) (h : e ≠ .invalid) : x.val.deq.len.toUInt64-x.val.a = (rest x.val).toUInt64 := by
  have lt : x.val.a.toNat ≤ x.val.deq.len := (enters x.property).mpr h
  simpa [rest,n] using word_sub lt

private theorem reverseSub (x : Before α q e) (h : e ≠ .invalid) :
    x.val.deq.len.toUInt64-(rest x.val).toUInt64 = x.val.a := by
  have le : x.val.a.toNat ≤ x.val.deq.len := (enters x.property).mpr h
  unfold rest n
  rw [word_sub (Nat.sub_le ..),Nat.sub_sub_self le]
  exact UInt64.ofNat_toNat

private theorem add (x : Before α q .full) :
    x.val.deq.head.toUInt64 + (env q (.start .full) x).scalar (selected q .left) =
      (x.val.deq.head+amount q x.val .left).toUInt64 := by
  rw [selected_val]; exact (UInt64.ofNat_add ..).symm

private def priorKey (w : Bool) := if w then Mark.cap else .head
private theorem prior (x : Current α q .right w) :
    (env q (.loop .right (.step w)) x).scalar (priorKey w) - 1 = x.val.r.deq.prior.toUInt64 := by
  have h : decide (x.val.r.deq.head = 0) = w := (active _ x.property).2
  have low := x.val.spare
  have positive : 0 < x.val.r.deq.cap := by omega
  rw [x.val.r.valid.prior positive]
  cases w
  · have nz := of_decide_eq_false h
    rw [if_neg nz]; exact word_sub (Nat.pos_of_ne_zero nz)
  · rw [if_pos (of_decide_eq_true h)]; exact word_sub positive

def calculate (q : Operation) (k : Phase) (f : IR.Bin) (a b : Number Mark) :
    Option (Calculation (env (α:=α) q k) f a b) := match k,f,a,b with
  | .start e,.sub,.ref .len,.ref .input => if h : e ≠ .invalid then some ⟨.ref .rest,fun x => sub x h⟩ else none
  | .start e,.sub,.ref .len,.ref .rest => if h : e ≠ .invalid then some ⟨.ref .input,fun x => reverseSub x h⟩ else none
  | .start .full,.add,.ref .head,.ref b =>
    if h : b = selected q .left then some ⟨.ref .sum,fun x => by subst b; exact add x⟩ else none
  | .loop .left _,.add,.ref .head,.ref .len | .loop .right _,.add,.ref .prev,.ref .len =>
    some ⟨.ref .sum,fun _ => (UInt64.ofNat_add ..).symm⟩
  | _,.add,.ref .head,.lit n =>
    if h : n = 1 then some ⟨.ref .inc,fun _ => by subst n; exact (UInt64.ofNat_add ..).symm⟩ else none
  | .loop _ (.step _),.sub,.ref .count,.lit n =>
    if h : n = 1 then
      some ⟨.ref .dec,fun x => by subst n; exact word_sub (Nat.pos_of_ne_zero (active _ x.property).1)⟩ else none
  | .loop .right (.step w),.sub,.ref b,.lit n =>
    if h : n = 1 ∧ b = priorKey w then some ⟨.ref .prev,fun x => by obtain ⟨rfl,rfl⟩ := h; exact prior x⟩ else none
  | _,_,_,_ => none

end Rotate

end Vive.Core.Reference.Library.WordDeque
