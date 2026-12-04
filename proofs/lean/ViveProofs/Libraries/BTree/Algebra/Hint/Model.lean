-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.State

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Hint

def exact_ (j : Nat) : Limits := ⟨j,j⟩
def bounds (m : Mode) (n o : Nat) : Limits := match m with
  | .merge k => k.bounds n o
  | .right => ⟨0,o⟩
  | .probe true => ⟨0,n⟩
  | .probe false => Kind.difference.bounds n o
  | .done => exact_ 0
  | .edge _ => exact_ 1
  | .drain => exact_ n
  | .skip _ => exact_ (n-1)

theorem shape (t : Trees) (s : State) (ok : Good t s) : bounds s.mode s.a.n s.b.n = (s.report t).bounds := by
  obtain ⟨mode,a,b⟩ := s
  have left : mode.leftOn → a.n = count_ t.a a.i := ok.left
  have right : mode.rightOn → b.n = count_ t.b b.i := ok.right
  cases mode with
  | merge k =>
    change k.bounds a.n b.n = k.bounds (count_ t.a a.i) (count_ t.b b.i)
    rw [left rfl,right rfl]
  | right =>
    change Limits.mk 0 b.n = ⟨0,count_ t.b b.i⟩
    rw [right rfl]
  | done | edge _ => rfl
  | drain =>
    change exact_ a.n = exact_ (count_ t.a a.i)
    rw [left rfl]
  | probe h =>
    cases h
    · have n : t.a.n ≤ b.n := ok.aux
      have sub := Nat.sub_eq_zero_of_le (Nat.le_trans ok.ca.2 n)
      change Limits.mk (a.n-b.n) a.n = ⟨0,count_ t.a a.i⟩
      change a.n-b.n = 0 at sub
      rw [sub,left rfl]
    · change Limits.mk 0 a.n = ⟨0,count_ t.a a.i⟩
      rw [left rfl]
  | skip side =>
    change exact_ (a.n-1) = exact_ (count_ t.a (a.i+1))
    have l := left rfl
    unfold count_ at *
    rw [show a.n-1 = t.a.n-(a.i+1) by omega]

theorem lower_le (s : State) (ok : Good t s) : (s.report t).bounds.lo ≤ (s.report t).bounds.hi := by
  rw [←shape _ _ ok]
  cases s.mode <;> (first | rename_i k; cases k <;> simp [bounds,Kind.bounds,exact_] <;> omega | simp [bounds,exact_])

theorem upper_fit (s : State) (ok : Good t s) (word_ : t.a.n + t.b.n < UInt64.size) : (s.report t).bounds.hi < UInt64.size := by
  rw [←shape _ _ ok]
  have one : 1 < UInt64.size := by decide
  have l := ok.ca.2
  have r := ok.cb.2
  cases s.mode <;> (first | rename_i k; cases k <;> simp [bounds,Kind.bounds,exact_] <;> omega | simp [bounds,exact_] <;> omega)

end Hint

end Algebra

end ViveProofs.Libraries.BTree
