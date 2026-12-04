-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Step.Worker

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Reader

def code (name : String) (b : Bool) : List Instr :=
  [.step (.set 2 (.lit (dir b))) 1 1,.step (.call name [] [0,2,1] []) 2 3,.ret true,.ret false]

structure Layout (p : Checked) (q : CheckedProc) (b : Bool) where
  target : Target p
  body : Body q (code target.name b) 1
  reader : Step.Layout p target.proc

def inspect (p : Checked) (q : CheckedProc) (b : Bool) : Option (Layout p q b) := do
  let t ← target p q 1
  return ⟨t,(← body? q (code t.name b) 1).down,← Step.inspect p t.proc⟩

def args (v : Arena) (x : Interval) (s : Cursor) (val : Option Value) :=
  #[some (value v s x),val]

theorem worker (g : Layout p q b) (fit : Fits v z) (ok : Consuming v s x) :
    ∃ cost out, Returns p pol cost (Machine.frame q (args v x s none)) m (decide x.live)
      (args v (x.next b) out (Step.output v x b)) m ∧ Consuming v out (x.next b) ∧ Step.Effect v x s b out := by
  let a := Bank.empty.set 0 (some (value v s x))
  obtain ⟨_,out,ran,pos,cp⟩ := Step.worker (m:=m) (pol:=pol) g.reader fit ok b
  have result : ∃ cost, Returns p pol cost (Machine.frame q (args v x s none)) m (decide x.live)
      (args v (x.next b) out (Step.output v x b)) m := by
    let y := x.next b
    let val := Step.output v x b
    apply StructuralKeys.Owned.returns
    refine Produces.start g.body (n:=3) (s:=a) ?_ rfl
    refine At.write (g.body.site 0) 2 (dir b) rfl ?_
    refine At.call g.target (g.body.site 1) (fun z => (z.set 0 (some (value v out y))).set 1 val) ran rfl
      (by exact Nat.le_refl 3) (restore_pair (by simp) (by simp) rfl) ?_
    cases decide x.live
    · exact At.finish (g.body.site 3) (args v y out val) rfl ⟨rfl,rfl,rfl⟩
    · exact At.finish (g.body.site 2) (args v y out val) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨cost,done⟩ := result
  exact ⟨cost,out,done,pos,cp⟩

end Reader

end Into

end ViveProofs.Libraries.BTree
