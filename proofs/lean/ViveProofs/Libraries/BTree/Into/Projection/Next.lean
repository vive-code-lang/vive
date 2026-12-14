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

namespace Next

def code (values : Bool) (target : String) : List Instr :=
  [.step (.unpack 0 [4]) 1 1,
   .step (.call target [] [4, 2] []) 2 6,
   .step (.unpack 2 (if values then [3,1] else [1,3])) 3 3,
   .step (.drop 3) 4 4,
   .step (.pack 0 [4]) 5 5,
   .ret true,
   .step (.pack 0 [4]) 7 7,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) (values b : Bool) :=
  Delegate p q (code values) 3 (fun t => Reader.Layout p t b)

def inspect (p : Checked) (q : CheckedProc) (values b : Bool) : Option (Layout p q values b) :=
  delegate p q 1 (code values) 3 (fun t => Reader.inspect p t b)

def args (v : Arena) (x : Interval) (s : Cursor) (item : Option Value) := #[some (image v s x),item]

theorem worker (g : Layout p q pick b) (fit : Fits v z) (ok : Consuming v s x) :
    ∃ cost out, Returns p pol cost (Machine.frame q (args v x s none)) m (decide x.live)
      (args v (x.next b) out (field pick v x b)) (releaseOther pick v x b m) ∧
      Consuming v out (x.next b) ∧ Step.Effect v x s b out := by
  let start := value v s x
  let y := x.next b
  obtain ⟨_,out,read_,pos,cp⟩ := Reader.worker (m:=m) (pol:=pol) g.inner fit ok
  let val := value v out y
  let i := x.rank b
  let mem := releaseOther pick v x b m
  have run_ : ∃ fuel, Returns p pol fuel (Machine.frame q (args v x s none)) m (decide x.live)
      (args v y out (field pick v x b)) mem := by
    let init := Bank.empty.set 0 (some (wrap start))
    apply Produces.returns
    refine Produces.start g.body (n:=5) (s:=init) ?_ rfl
    refine Records.unpack (g.body.site 0) [start] rfl ?_
    refine At.call g.target (g.body.site 1) (fun b_ => (b_.set 4 (some val)).set 2 (Step.output v x b))
      read_ rfl (restore_pair rfl) ?_
    by_cases live : x.live
    · simp only [Step.output,field,Interval.pick,live,decide_true,↓reduceIte,Option.map_some,mem,releaseOther]
      refine Records.unpack (g.body.site 2) [v.key i,v.value i] rfl ?_
      refine dispose (g.body.site 3) (part (!pick) v i) (by cases pick <;> rfl) ?_
      refine Records.pack (g.body.site 4) [val] (by cases pick <;> rfl) ?_
      refine At.finish (g.body.site 5) (args v y out (some (part pick v i))) (by cases pick <;> rfl) ⟨rfl,rfl,rfl⟩
    · simp only [Step.output,field,Interval.pick,live,decide_false,↓reduceIte,Option.map_none,mem,releaseOther]
      refine Records.pack (g.body.site 6) [val] rfl ?_
      exact At.finish (g.body.site 7) (args v y out none) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨cost,done_⟩ := run_
  exact ⟨cost,out,done_,pos,cp⟩

end Next

end Projection

end Into

end ViveProofs.Libraries.BTree
