-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Resize.Slots

/-! A public unsigned target is compared with the original length
    before subtraction. The active cursor’s countdown and physical
    increment stay within the capacity until the loop completes. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Resize
open Adapter

def growing : Path → Bool | .grow _ => true | _ => false
private abbrev Before (t : Path) := Sample (classify (α:=α)) t
private theorem cuts (x : Before (α:=α) t) : IR.Cmp.lt.eval x.val.a x.val.deq.len.toUInt64 = decide (t = .cut) := by
  have a : x.val.a.toNat < x.val.deq.len ↔ t = .cut := by
    have ok := holds x.property
    cases t <;> simp [Holds,target] at ok <;> simp <;> omega
  simpa [a] using cmp_lt x.val.a.toNat_lt x.val.valid.length
private theorem grows (x : Before (α:=α) t) : IR.Cmp.lt.eval x.val.deq.len.toUInt64 x.val.a = growing t := by
  have a : x.val.deq.len < x.val.a.toNat ↔ growing t := by
    have ok := holds x.property
    cases t <;> simp [Holds,target] at ok <;> simp [growing] <;> omega
  simpa [a] using cmp_lt x.val.valid.length x.val.a.toNat_lt
private theorem same (x : Before (α:=α) t) : IR.Cmp.eq.eval x.val.deq.len.toUInt64 x.val.a = decide (t = .same) := by
  have a : x.val.deq.len = x.val.a.toNat ↔ t = .same := by
    have ok := holds x.property
    cases t <;> simp [Holds,target] at ok <;> simp <;> omega
  simpa [a] using equals x.val.valid.length x.val.a.toNat_lt

private theorem last (x : Input α k (.loop t)) : IR.Cmp.eq.eval (x.val.rem-1).toUInt64 0 = decide (t = .done) := by
  have size := x.val.r.valid.length
  rw [isZero (by unfold Run.rem; omega)]
  cases t
  · have h := stops x.val x.property
    simp [Run.rem]; omega
  · have h := (progresses x.val x.property).1
    simp [Run.rem]; omega

private theorem wrap (x : Input α k (.loop (.more b))) :
    IR.Cmp.eq.eval (x.val.r.deq.pos x.val.i+1).toUInt64 x.val.r.deq.cap.toUInt64 = b := by
  have small := x.val.r.valid.position x.val.bounded
  have cap := x.val.r.valid.word
  exact (equals (by change _ < 2^64; omega) cap).trans (progresses _ x.property).2

def compare (k : Kind) (s : Phase) (op : IR.Cmp) (a b : Number Mark) : Option (Comparison (env (α:=α) k s) op a b) :=
  match s,op,a,b with
  | .start t,.lt,.ref .target,.ref .len => some ⟨decide (t = .cut),cuts⟩
  | .start t,.lt,.ref .len,.ref .target => some ⟨growing t,grows⟩
  | .start t,.eq,.ref .len,.ref .target => some ⟨decide (t = .same),same⟩
  | .loop t,.eq,.ref .dec,.lit n => if h : n = 0 then some ⟨decide (t = .done),fun x => by subst n; exact last x⟩ else none
  | .loop (.more b),.eq,.ref .inc,.ref .cap => some ⟨b,wrap⟩
  | _,_,_,_ => none

private theorem dropSize (x : Before (α:=α) .cut) : x.val.deq.len.toUInt64 - x.val.a = (excess x.val).toUInt64 := by
  have h : x.val.a.toNat ≤ x.val.deq.len := Nat.le_of_lt (holds x.property)
  simpa [excess,target] using word_sub h
private theorem addSize (x : Before (α:=α) (.grow b)) : x.val.a-x.val.deq.len.toUInt64 = (need x.val).toUInt64 := by
  have h : x.val.deq.len ≤ x.val.a.toNat := Nat.le_of_lt (holds x.property).1
  simpa [need,target] using word_sub h

def calculate (k : Kind) (s : Phase) (op : IR.Bin) (a b : Number Mark) : Option (Calculation (env (α:=α) k s) op a b) :=
  match k,s,op,a,b with
  | .cut,.start .cut,.sub,.ref .len,.ref .target => some ⟨.ref .count,dropSize⟩
  | .cut,.start .cut,.add,.ref .oldHead,.ref .target =>
    some ⟨.ref .sum,fun x => by change x.val.deq.head.toUInt64+x.val.a=(x.val.deq.head+x.val.a.toNat).toUInt64; simp⟩
  | .resize,.start (.grow _),.sub,.ref .target,.ref .len => some ⟨.ref .count,addSize⟩
  | .resize,.start (.grow true),.add,.ref .head,.ref .len => some ⟨.ref .sum,fun _ => (UInt64.ofNat_add ..).symm⟩
  | _,.loop _,.sub,.ref .count,.lit n =>
    if h : n = 1 then some ⟨.ref .dec,fun x => by
      subst n; exact word_sub (show 1 ≤ x.val.rem by have := x.val.live; unfold Run.rem; omega)⟩ else none
  | _,.loop _,.add,.ref .pos,.lit n =>
    if h : n = 1 then some ⟨.ref .inc,fun _ => by subst n; exact (UInt64.ofNat_add ..).symm⟩ else none
  | _,_,_,_,_ => none

end Resize

end Vive.Core.Reference.Library.WordDeque
