-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Projection.Next

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Projection

namespace SetNext

def code (target : String) : List Instr :=
  [.step (.unpack 0 [4]) 1 1,
   .step (.call target [] [4, 2] []) 2 5,
   .step (.unpack 2 [1, 3]) 3 3,
   .step (.pack 0 [4]) 4 4,
   .ret true,
   .step (.pack 0 [4]) 6 6,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) (b : Bool) := Delegate p q code 3 (fun t => Reader.Layout p t b)
def inspect (p : Checked) (q : CheckedProc) (b : Bool) : Option (Layout p q b) :=
  delegate p q 1 code 3 (fun t => Reader.inspect p t b)

theorem worker (g : Layout p q b) (fit : Fits v z) (ok : Consuming v s x) :
    ∃ fuel out, Returns p pol fuel (Machine.frame q (Next.args v x s none)) m (decide x.live)
      (Next.args v (x.next b) out (field false v x b)) m ∧ Consuming v out (x.next b) ∧ Step.Effect v x s b out := by
  let src := value v s x
  let y := x.next b
  obtain ⟨_,out,ran,pos,effect⟩ := Reader.worker (m:=m) (pol:=pol) g.inner fit ok
  let end_ := value v out y
  let i := x.rank b
  have proof : ∃ fuel, Returns p pol fuel (Machine.frame q (Next.args v x s none)) m (decide x.live)
      (Next.args v y out (field false v x b)) m := by
    apply StructuralKeys.Owned.returns
    refine Produces.start g.body (n:=5) (s:=Bank.empty.set 0 (some (wrap src))) ?_ rfl
    refine Records.unpack (g.body.site 0) [src] rfl ?_
    refine At.call g.target (g.body.site 1) (fun u => (u.set 4 (some end_)).set 2 (Step.output v x b)) ran rfl
      (by exact Nat.le_refl 2) (restore_pair (by simp) (by simp) rfl) ?_
    by_cases live : x.live
    · simp only [Step.output,field,Interval.pick,live,decide_true,↓reduceIte,Option.map_some]
      refine Records.unpack (g.body.site 2) [v.key i,v.value i] rfl ?_
      refine Records.pack (g.body.site 3) [end_] rfl ?_
      exact At.finish (g.body.site 4) (Next.args v y out (some (v.key i))) rfl ⟨rfl,rfl,rfl⟩
    · simp only [Step.output,field,Interval.pick,live,decide_false,↓reduceIte,Option.map_none]
      refine Records.pack (g.body.site 5) [end_] rfl ?_
      exact At.finish (g.body.site 6) (Next.args v y out none) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨cost,done_⟩ := proof
  exact ⟨cost,out,done_,pos,effect⟩

end SetNext

end Projection

end Into

end ViveProofs.Libraries.BTree
