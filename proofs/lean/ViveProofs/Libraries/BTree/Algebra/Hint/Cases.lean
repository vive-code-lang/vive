-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Hint.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Hint

variable {p : Checked} {pol : RunPolicy} {m : Memory} {t : Trees}
  (g : Layout q) (s : State) (l : s.a.n < UInt64.size) (r : s.b.n < UInt64.size)
include g

include l r in
theorem all : PC p pol q t m s 5 (Kind.union.bounds s.a.n s.b.n) := by
  refine largest (g.site 5) l r rfl rfl ?_
  refine At.bin (g.site 6) (add s.a.n s.b.n) rfl ?_
  exact emit (g.site 7) (g.site 8) (g.site 9) rfl rfl rfl

theorem either : PC p pol q t m s 23 (Kind.symmetric.bounds s.a.n s.b.n) := by
  refine At.bin (g.site 23) (add s.a.n s.b.n) rfl ?_
  exact emit (g.site 24) (g.site 25) (g.site 26) rfl rfl rfl

include l r in
theorem common : PC p pol q t m s 11 (Kind.intersection.bounds s.a.n s.b.n) := by
  refine Resident.selectMin (g.site 11) l r rfl rfl ?_
  exact emit (g.site 12) (g.site 13) (g.site 14) rfl rfl rfl

include l r in
theorem subtract : PC p pol q t m s 17 (Kind.difference.bounds s.a.n s.b.n) := by
  refine Resident.selectMin (g.site 17) l r rfl rfl ?_
  have eq : s.a.n - min s.a.n s.b.n = s.a.n - s.b.n := by omega
  have diff := Library.word_sub (Nat.min_le_left s.a.n s.b.n)
  rw [eq] at diff
  refine At.bin (g.site 18) diff rfl ?_
  exact emit (g.site 19) (g.site 20) (g.site 21) rfl rfl rfl

theorem left : PC p pol q t m s 28 ⟨0,s.a.n⟩ :=
  emit (g.site 28) (g.site 29) (g.site 30) rfl rfl rfl

theorem right : PC p pol q t m s 32 ⟨0,s.b.n⟩ :=
  emit (g.site 32) (g.site 33) (g.site 34) rfl rfl rfl

theorem singleton : PC p pol q t m s 41 (exact_ 1) :=
  emit (g.site 41) (g.site 42) (g.site 43) rfl rfl rfl

theorem spent : PC p pol q t m s 36 (exact_ 0) :=
  emit (g.site 36) (g.site 37) (g.site 38) rfl rfl rfl

theorem drain : PC p pol q t m s 45 (exact_ s.a.n) :=
  emit (g.site 45) (g.site 46) (g.site 47) rfl rfl rfl

theorem trimmed (positive : 1 ≤ s.a.n) : PC p pol q t m s 48 (exact_ (s.a.n-1)) := by
  refine At.bin (g.site 48) (Library.word_sub positive) rfl ?_
  refine At.bin (g.site 49) (Library.word_sub positive) rfl ?_
  exact emit (g.site 50) (g.site 51) (g.site 52) rfl rfl rfl

end Hint

end Algebra

end ViveProofs.Libraries.BTree
