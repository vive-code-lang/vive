-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Projection.Field

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Projection

namespace Next

abbrev Layout (p : Checked) (q : CheckedProc) (values b : Bool) :=
  Delegate p q (fun name => Reader.code name b) 1 (fun t => Field.Layout p t values)
def inspect (p : Checked) (q : CheckedProc) (values b : Bool) : Option (Layout p q values b) :=
  delegate p q 1 (fun name => Reader.code name b) 1 (fun t => Field.inspect p t values)

def args (v : Arena) (x : Interval) (s : Cursor) (val : Option Value) :=
  #[some (image v s x),val]

theorem worker (g : Layout p q pick b) (fit : Fits v z) (ok : Consuming v s x) :
    ∃ cost out, Returns p pol cost (Machine.frame q (args v x s none)) m (decide x.live)
      (args v (x.next b) out (field pick v x b)) (releaseOther pick v x b m) ∧ Consuming v out (x.next b) ∧ Step.Effect v x s b out := by
  let a := Bank.empty.set 0 (some (image v s x))
  obtain ⟨_,out,ran,pos,cp⟩ := Field.worker (m:=m) (pol:=pol) g.inner fit ok b
  have result : ∃ cost, Returns p pol cost (Machine.frame q (args v x s none)) m (decide x.live)
      (args v (x.next b) out (field pick v x b)) (releaseOther pick v x b m) := by
    let y := x.next b
    let val := field pick v x b
    apply StructuralKeys.Owned.returns
    refine Produces.start g.body (n:=3) (s:=a) ?_ rfl
    refine At.write (g.body.site 0) 2 (dir b) rfl ?_
    refine At.call g.target (g.body.site 1) (fun z => (z.set 0 (some (image v out y))).set 1 val) ran rfl
      (by exact Nat.le_refl 3) (restore_pair (by simp) (by simp) rfl) ?_
    cases decide x.live
    · exact At.finish (g.body.site 3) (args v y out val) rfl ⟨rfl,rfl,rfl⟩
    · exact At.finish (g.body.site 2) (args v y out val) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨cost,done⟩ := result
  exact ⟨cost,out,done,pos,cp⟩

end Next

end Projection

end Into

end ViveProofs.Libraries.BTree
