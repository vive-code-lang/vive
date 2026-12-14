-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Strategy.Bounds

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Strategy

open Relations.Merge (test)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  (t : Trees) (g : Layout p q t.a.projection)
include g

def start (t : Trees) (k : Kind) := ((base t k Bank.empty).put 13 0).put 14 1

private theorem filter (f : Filtering) : PC p q pol m t f.kind 6 (start t f.kind) := by
  refine testZero (g.body.site 6) t.a.fit rfl ?_ ?_
  · intro empty_
    refine At.set (g.body.site 7) 7 rfl ?_
    exact At.rebase (written (g.body.site 8) (f.empty empty_)) rfl
  intro l
  refine At.write (g.body.site 9) 6 f.apart.word (by cases f <;> rfl) ?_
  refine testZero (g.body.site 10) t.b.fit rfl ?_ ?_
  · intro empty_
    have no : t.holds false 0 0 := (Trees.noRight (by unfold Trees.leftIn;omega) (by omega)).mpr rfl
    exact At.rebase (apart (g.body.site 11) (g.body.site 12) f no) rfl
  · intro r
    exact At.rebase (fun s => extrema t g f s (by omega) (by omega)) rfl

theorem worker (k : Kind) :
    ∃ cost v, Returns p pol cost (Machine.frame q (args t k none)) m true (args t k (some v)) m ∧ Plan t k v := by
  have proof : Produces p pol (Machine.frame q (args t k none)) m (post t k m) := by
    refine Produces.start g.body (n:=15) (s:=base t k Bank.empty) ?_ rfl
    refine At.set (g.body.site 0) 0 rfl ?_
    refine At.set (g.body.site 1) 1 rfl ?_
    cases k
    · exact test (g.body.site 2) true rfl (At.rebase (same (g.body.site 4) (g.body.site 5)) rfl)
    · exact test (g.body.site 2) false rfl (test (g.body.site 3) false rfl (filter t g .common))
    · exact test (g.body.site 2) false rfl (test (g.body.site 3) false rfl (filter t g .absent))
    · exact test (g.body.site 2) false rfl (test (g.body.site 3) true rfl (At.rebase (same (g.body.site 4) (g.body.site 5)) rfl))
  obtain ⟨n,_,_,_,ran,v,rfl,rfl,rfl,ok⟩ := proof
  exact ⟨n,v,ran,ok⟩

end Strategy

end Algebra

end ViveProofs.Libraries.BTree
