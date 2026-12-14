-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Hint.Select
import ViveProofs.Libraries.BTree.Algebra.Hint.Cases

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Hint

theorem formula (g : Layout q) (t : Trees) (s : State) (ok : Good t s) :
    PC p pol q t m s (destination s.mode) (ask s) := by
  have l := Nat.lt_of_le_of_lt ok.ca.2 t.a.fit
  have r := Nat.lt_of_le_of_lt ok.cb.2 t.b.fit
  obtain ⟨mode,a,b⟩ := s
  cases mode with
  | merge k =>
    cases k
    · exact all g _ l r
    · exact common g _ l r
    · exact subtract g _ l r
    · exact either g _
  | probe v =>
    cases v
    · exact subtract g _ l r
    · exact left g _
  | right => exact right g _
  | done => exact spent g _
  | edge last => cases last <;> exact singleton g _
  | drain => exact drain g _
  | skip last =>
    have lt : a.i < t.a.n := ok.aux
    have eq : a.n=t.a.n-a.i := ok.left rfl
    have pos : 1 ≤ a.n := by omega
    cases last <;> exact trimmed g _ pos

theorem worker (g : Layout q) (t : Trees) (s : State) (ok : Good t s) :
    ∃ n, Returns p pol n (Machine.frame q (args t s none)) m true (args t s (some (s.report t).bounds)) m := by
  rw [←shape t s ok]
  apply Produces.returns
  refine Produces.start g (n:=16) (s:=init t s) ?_ rfl
  refine At.write (g.site 0) 5 s.a.n.toUInt64 rfl ?_
  refine At.write (g.site 1) 6 s.b.n.toUInt64 rfl ?_
  refine At.write (g.site 2) 7 s.mode.word rfl ?_
  exact select g (formula g t s ok)

end Hint

end Algebra

end ViveProofs.Libraries.BTree
