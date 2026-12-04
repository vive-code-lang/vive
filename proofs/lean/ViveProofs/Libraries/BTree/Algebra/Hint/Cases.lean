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

private theorem total (x : Nat) :
    At p pol q 10 14 m ((prepared t s).set 3 (reg x)) (post t s m ⟨x,s.a.n+s.b.n⟩) := by
  refine At.compute (g.site 14) 4 (add s.a.n s.b.n) rfl (At.jump (g.site 15) ?_)
  exact finish g s ⟨x,s.a.n+s.b.n⟩

include l r in
theorem all : PC p pol q t m s 11 (Kind.union.bounds s.a.n s.b.n) := by
  refine largest (g.site 11) l r rfl rfl (At.jump (g.site 12) ?_)
  exact total g s (max s.a.n s.b.n)

theorem either : PC p pol q t m s 13 (Kind.symmetric.bounds s.a.n s.b.n) := by
  refine At.write (g.site 13) 3 0 rfl ?_
  exact total g s 0

include l r in
theorem common : PC p pol q t m s 16 (Kind.intersection.bounds s.a.n s.b.n) := by
  refine At.write (g.site 16) 3 0 rfl ?_
  refine Resident.selectMin (g.site 17) l r rfl rfl (At.jump (g.site 18) ?_)
  exact finish g s ⟨0,min s.a.n s.b.n⟩

include l r in
theorem subtract : PC p pol q t m s 19 (Kind.difference.bounds s.a.n s.b.n) := by
  refine At.write (g.site 19) 3 (s.a.n.toUInt64-s.b.n.toUInt64) rfl ?_
  refine lower (g.site 20) l r rfl rfl rfl ?_
  refine At.write (g.site 21) 4 s.a.n.toUInt64 rfl (At.jump (g.site 22) ?_)
  exact finish g s ⟨s.a.n-s.b.n,s.a.n⟩

theorem left : PC p pol q t m s 23 ⟨0,s.a.n⟩ := by
  refine At.write (g.site 23) 3 0 rfl ?_
  refine At.write (g.site 24) 4 s.a.n.toUInt64 rfl (At.jump (g.site 25) ?_)
  exact finish g s ⟨0,s.a.n⟩

theorem right : PC p pol q t m s 26 ⟨0,s.b.n⟩ := by
  refine At.write (g.site 26) 3 0 rfl ?_
  refine At.write (g.site 27) 4 s.b.n.toUInt64 rfl (At.jump (g.site 28) ?_)
  exact finish g s ⟨0,s.b.n⟩

theorem singleton : PC p pol q t m s 34 (exact_ 1) := by
  refine At.write (g.site 34) 3 1 rfl ?_
  refine At.write (g.site 35) 4 1 rfl (At.jump (g.site 36) ?_)
  exact finish g s (exact_ 1)

theorem spent : PC p pol q t m s 37 (exact_ 0) := by
  refine At.write (g.site 37) 3 0 rfl ?_
  refine At.write (g.site 38) 4 0 rfl ?_
  exact finish g s (exact_ 0)

private theorem exactly (x : Nat) : At p pol q 10 32 m ((prepared t s).set 3 (reg x)) (post t s m (exact_ x)) := by
  refine At.write (g.site 32) 4 x.toUInt64 rfl (At.jump (g.site 33) ?_)
  exact finish g s (exact_ x)

theorem drain (mode : s.mode.word=10) : PC p pol q t m s 29 (exact_ s.a.n) := by
  refine At.write (g.site 29) 3 s.a.n.toUInt64 rfl ?_
  exact At.eq (g.site 30) s.mode.word rfl (fun _ => exactly g s s.a.n) (fun no => (no mode).elim)

theorem trimmed (mode : s.mode.word≠10) (positive : 1 ≤ s.a.n) : PC p pol q t m s 29 (exact_ (s.a.n-1)) := by
  refine At.write (g.site 29) 3 s.a.n.toUInt64 rfl ?_
  refine At.eq (g.site 30) s.mode.word rfl (fun yes => (mode yes).elim) (fun _=>?_)
  refine At.compute (g.site 31) 3 (Library.word_sub positive) rfl ?_
  exact exactly g s (s.a.n-1)

end Hint

end Algebra

end ViveProofs.Libraries.BTree
