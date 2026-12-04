-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Strategy.Bounds

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Strategy

open Relations.Merge (test)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  (t : Trees) (g : Layout p q t.a.projection) (f : Filtering)
include g

def start (t : Trees) (k : Kind) := ((base t k Bank.empty).put 11 0).put 12 1

private theorem sizes_ : PC p q pol m t f.kind 4 (start t f.kind) := by
  obtain ⟨_,a⟩ := Into.Projection.Size.worker (pol:=pol) (m:=m) g.lengthJob t.a
  obtain ⟨_,b⟩ := Into.Projection.Size.worker (pol:=pol) (m:=m) g.lengthJob t.b
  refine At.call g.length (g.body.site 4) (·.set 4 (reg t.a.n)) a rfl (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
  refine At.call g.length (g.body.site 5) (·.set 5 (reg t.b.n)) b rfl (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
  refine testZero (g.body.site 6) t.a.fit rfl ?_ ?_
  · intro empty_
    exact At.rebase (result g .done (f.empty empty_)) rfl
  intro l
  refine testZero (g.body.site 7) t.b.fit rfl ?_ ?_
  · intro empty_
    have no : t.holds false 0 0 := (Trees.noRight (by unfold Trees.leftIn;omega) (by omega)).mpr rfl
    exact At.rebase (apart g f no) rfl
  · intro r
    exact At.rebase (fun s => extrema t g f s (by omega) (by omega)) rfl

theorem worker (k : Kind) :
    ∃ cost v, Returns p pol cost (Machine.frame q (args t k none)) m true (args t k (some v)) m ∧ Plan t k v := by
  have proof : Produces p pol (Machine.frame q (args t k none)) m (post t k m) := by
    refine Produces.start g.body (n:=13) (s:=base t k Bank.empty) ?_ rfl
    refine At.write (g.body.site 0) 11 0 rfl ?_
    refine At.write (g.body.site 1) 12 1 rfl ?_
    cases k
    · exact test (g.body.site 2) true rfl (At.rebase (same g t .union) rfl)
    · exact test (g.body.site 2) false rfl (test (g.body.site 3) false rfl (sizes_ t g .common))
    · exact test (g.body.site 2) false rfl (test (g.body.site 3) false rfl (sizes_ t g .absent))
    · exact test (g.body.site 2) false rfl (test (g.body.site 3) true rfl (At.rebase (same g t .symmetric) rfl))
  obtain ⟨n,_,_,_,ran,v,rfl,rfl,rfl,ok⟩ := proof
  exact ⟨n,v,ran,ok⟩

end Strategy

end Algebra

end ViveProofs.Libraries.BTree
