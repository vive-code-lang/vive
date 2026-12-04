-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Order.Model

/-! The primitive comparison tests byte views for equal length
    and identical residents at all relative offsets. It has the
    same predicate as the lexicographic comparison worker. -/
namespace Vive.Core.Reference.Library.Bytes.Order.Guard

def same (p : Pair) := decide (p.order=1)
theorem same_iff (p : Pair) : same p ↔ p.left.length=p.right.length ∧ ∀ i<p.common,p.a i=p.b i := by
  rw [same,decide_eq_true_eq,Pair.equal_iff]
private def all (p : Pair) (xs : List Nat) := xs.all (fun i => decide (p.a i=p.b i))
private theorem decides (p : Pair) (len : p.left.length=p.right.length) :
    all p (List.range p.left.length)=same p := by
  apply Bool.eq_iff_iff.mpr
  rw [same_iff]
  simp [all,List.all_eq_true,len,Pair.common]
private abbrev State := MProd (Option Bool) PUnit
private def begin_ : State := ⟨none,⟨⟩⟩
private def bad : State := ⟨some false,⟨⟩⟩
private def lane (p : Pair) (i : Nat) (_ : State) : Result (ForInStep State) :=
  if p.a i != p.b i then .ok (.done bad) else .ok (.yield begin_)
private theorem loop (p : Pair) (ks : List Nat) :
    forIn ks begin_ (lane p) = .ok (if all p ks then begin_ else bad) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.forIn_cons]
    by_cases h : p.a k=p.b k
    · simpa [lane,h,bind,Except.bind,all] using ih
    · simp [lane,h,bind,Except.bind,pure,Except.pure,all]

theorem result (p : Pair) (a : liveAt s i=.ok (.byteView p.left)) (b : readByteView s j=.ok p.right) :
    equalViewValues s p.memory i j=.ok (same p) := by
  simp only [equalViewValues,a,b,bind,Except.bind]
  by_cases h : p.left.length=p.right.length
  · rw [if_neg (by simp [h]),Std.Range.forIn_eq_forIn_range']
    simp only [Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,←List.range_eq_range']
    change (forIn (List.range p.left.length) begin_ (lane p) >>= _) = _
    rw [loop,decides p h]
    cases same p <;> rfl
  · have no : same p=false := Bool.eq_false_iff.mpr (fun e => h ((same_iff p).mp e).1)
    simp [h,no,pure,Except.pure]

end Vive.Core.Reference.Library.Bytes.Order.Guard
