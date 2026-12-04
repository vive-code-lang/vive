-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Projection.Close

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Projection

def part (values : Bool) (v : Arena) (i : Nat) := if values then v.value i else v.key i
def field (values : Bool) (v : Arena) (x : Interval) (b : Bool) := (x.pick b).map (part values v)
def releaseOther (values : Bool) (v : Arena) (x : Interval) (b : Bool) (m : Memory) :=
  if x.live then release (part (!values) v (x.rank b)) m else m

namespace Field

def code (values : Bool) (target : String) : List Instr :=
  [.step (.unpack 0 [6]) 1 1,
   .step (.set 5 (.reg 1)) 2 2,
   .step (.call target [] [6, 5, 3] []) 3 7,
   .step (.unpack 3 (if values then [4,2] else [2,4])) 4 4,
   .step (.drop 4) 5 5,
   .step (.pack 0 [6]) 6 6,
   .ret true,
   .step (.pack 0 [6]) 8 8,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) (values : Bool) := Delegate p q (code values) 4 (Step.Layout p)
def inspect (p : Checked) (q : CheckedProc) (values : Bool) : Option (Layout p q values) :=
  delegate p q 2 (code values) 4 (Step.inspect p)

def args (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (item : Option Value) :=
  #[some (image v s x),word (dir b),item]

theorem worker (g : Layout p q pick) (fit : Fits v z) (ok : Consuming v s x) (b : Bool) :
    ∃ cost out, Returns p pol cost (Machine.frame q (args v x s b none)) m (decide x.live)
      (args v (x.next b) out b (field pick v x b)) (releaseOther pick v x b m) ∧
      Consuming v out (x.next b) ∧ Step.Effect v x s b out := by
  let start := value v s x
  let y := x.next b
  obtain ⟨_,out,read_,pos,cp⟩ := Step.worker (m:=m) (pol:=pol) g.inner fit ok b
  let val := value v out y
  let i := x.rank b
  let mem := releaseOther pick v x b m
  have run_ : ∃ fuel, Returns p pol fuel (Machine.frame q (args v x s b none)) m (decide x.live)
      (args v y out b (field pick v x b)) mem := by
    let init := (Bank.empty.set 0 (some (wrap start))).put 1 (dir b)
    apply StructuralKeys.Owned.returns
    refine Produces.start g.body (n:=7) (s:=init) ?_ rfl
    refine Records.unpack (g.body.site 0) [start] rfl ?_
    refine At.write (g.body.site 1) 5 (dir b) rfl ?_
    refine At.call g.target (g.body.site 2) (fun b_ => (b_.set 6 (some val)).set 3 (Step.output v x b))
      read_ rfl (by exact Nat.le_refl 3) (restore_pair (by simp) (by simp) rfl) ?_
    by_cases live : x.live
    · simp only [Step.output,field,Interval.pick,live,decide_true,↓reduceIte,Option.map_some,mem,releaseOther]
      refine Records.unpack (g.body.site 3) [v.key i,v.value i] rfl ?_
      refine dispose (g.body.site 4) (part (!pick) v i) (by cases pick <;> rfl) ?_
      refine Records.pack (g.body.site 5) [val] (by cases pick <;> rfl) ?_
      refine At.finish (g.body.site 6) (args v y out b (some (part pick v i))) (by cases pick <;> rfl) ⟨rfl,rfl,rfl⟩
    · simp only [Step.output,field,Interval.pick,live,decide_false,↓reduceIte,Option.map_none,mem,releaseOther]
      refine Records.pack (g.body.site 7) [val] rfl ?_
      exact At.finish (g.body.site 8) (args v y out b none) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨cost,done_⟩ := run_
  exact ⟨cost,out,done_,pos,cp⟩

end Field

end Projection

end Into

end ViveProofs.Libraries.BTree
