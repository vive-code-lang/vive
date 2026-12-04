-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Next.Code
import ViveProofs.Libraries.BTree.Relations.Extrema

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Next

open Relations.Merge (test)

def pick (g : Layout p q pr) (last : Bool) := if last then g.last else g.first
def single (last : Bool) (a b : Arm) := State.mk (.edge last) a b
private theorem selectKey (g : Edge.Set.Layout p q last) (v : Arena) (valid : Valid v) (l : 0<v.n) :
    ∃ n, Returns p pol n (Machine.frame q (Edge.Set.args v none)) m true
      (Edge.Set.args v (ref (v.key (Extrema.pos v last)))) m := by
  have eq : Edge.rank v last = some (Extrema.pos v last) := by cases last <;> simp [Edge.rank,Edge.endpoint,Extrema.pos,Edge.flag,l]
  simpa [Edge.key,member,eq,ref] using Edge.Set.worker (m:=m) (pol:=pol) g v valid

theorem edge (t : Trees) (g : Layout p q t.a.projection) (last : Bool) (h : Good t (single last a b)) :
    PC p q pol m t (single last a b) (if last then 16 else 14) s := by
  let c := single last a b
  let d := stopped c
  let i := Extrema.pos t.a last
  let out := some (Origin.left i)
  have live : 0<t.a.n := h.aux
  have site : q.code[if last then 16 else 14]? = some (.step (.call (pick g last).name [] [0,3] []) 24 27) := by
    cases last
    · exact g.body.site 14
    · exact g.body.site 16
  have sel : Edge.Set.Layout p (pick g last).proc last := by
    cases last
    · exact g.firstJob
    · exact g.lastJob
  have move : Effect t (c.report t) (d.report t) out := by
    refine ⟨Extrema.inside _ last live,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro z
      change tie t.a.order (t.a.key i) z ↔ (true = true ∧ tie t.a.order (t.a.key i) z) ∨ False
      simp
    · exact fun _ no => no.elim
    · exact Nat.le_refl 1
    · exact Nat.le_refl 1
  obtain ⟨_,got⟩ := selectKey (m:=m) (pol:=pol) sel t.a (Relations.checked t.left) live
  refine At.call (pick g last) site (·.set 3 (Algebra.output t out)) got rfl
    (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
  refine At.write (g.body.site 24) 6 7 rfl ?_
  exact At.rebase (finish (c:=c) g d out (Good.done h.ca h.cb) (State.refl c) move) rfl


end Next

end Algebra

end ViveProofs.Libraries.BTree
