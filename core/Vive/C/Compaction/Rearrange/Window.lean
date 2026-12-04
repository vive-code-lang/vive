-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Rearrange.Exchange

/-! A range update preserves the complete physical descriptor and the
backing cells outside the permitted interval, including spare storage. -/
namespace Vive.C.Compaction.Rearrange

structure Frame (i j : Nat) (b t : Buffer α) : Prop where
  base : t.base = b.base
  cap : t.cap = b.cap
  len : t.len = b.len
  outside : ∀ k, k < i ∨ j ≤ k → t.data k = b.data k

theorem Frame.refl (b : Buffer α) : Frame i j b b := ⟨rfl,rfl,rfl,fun _ _ => rfl⟩

theorem Frame.widen (f : Frame i j b t) (l : u ≤ i) (r : j ≤ v) : Frame u v b t :=
  ⟨f.base,f.cap,f.len,fun k away => f.outside k (by omega)⟩

theorem Frame.trans (f : Frame i j b t) (g : Frame i j t z) : Frame i j b z :=
  ⟨g.base.trans f.base,g.cap.trans f.cap,g.len.trans f.len,fun k away => (g.outside k away).trans (f.outside k away)⟩

theorem frame_swap (b : Buffer α) (i j : Nat) (le : i ≤ j) :
    Frame i (j+1) b (swapped b i j x y) := by
  refine ⟨rfl,rfl,rfl,fun k away => ?_⟩
  simp [swapped,Cells.write,show i ≠ k by omega,show j ≠ k by omega]

theorem Span.replace {cells : Cells α} (pre post : List α) (live : Span cells 0 (pre ++ a :: post)) :
    Span (cells.write pre.length b) 0 (pre ++ b :: post) := by
  rw [Span.append,Nat.zero_add] at live ⊢
  exact ⟨live.1.outside (by omega),by simp [Cells.write],live.2.2.outside (by omega)⟩

theorem exchanged {b : Buffer α} (pre rest post : List α)
    (model : b.Models cap (pre ++ x :: (rest ++ y :: post)).toArray) :
    let i := pre.length
    let j := pre.length+rest.length+1
    b.data i = some x ∧ b.data j = some y ∧
      (swapped b i j x y).Models cap (pre ++ y :: (rest ++ x :: post)).toArray := by
  intro i j
  have live : Span b.data 0 (pre ++ x :: (rest ++ y :: post)) := by simpa using model.live
  have len : (pre ++ x::rest).length = j := by simp [j,Nat.add_assoc]
  have left : b.data i = some x := by
    rw [Span.append,Nat.zero_add] at live
    exact live.2.1
  have right : b.data j = some y := by
    have h : Span b.data 0 ((pre ++ x::rest) ++ y::post) := by simpa only [List.append_assoc,List.cons_append] using live
    rw [Span.append,len,Nat.zero_add] at h
    exact h.2.1
  refine ⟨left,right,model.cap_eq,?_,model.room,?_⟩
  · simpa [swapped] using model.size
  · have h : Span (b.data.write i y) 0 ((pre++y::rest) ++ y::post) := by
      rw [List.append_assoc,List.cons_append]
      exact Span.replace pre _ live
    have next := Span.replace (b := x) (pre++y::rest) post h
    simpa only [swapped,show (pre++y::rest).length=j by simp [j,Nat.add_assoc],List.append_assoc,List.cons_append,
      List.toList_toArray] using next

end Vive.C.Compaction.Rearrange
