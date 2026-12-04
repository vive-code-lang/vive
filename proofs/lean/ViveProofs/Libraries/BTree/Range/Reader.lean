-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Step

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Range

open Traversal

namespace Reader

def code (name : String) (b : Bool) : List Instr :=
  [.step (.set 3 (.lit (dir b))) 1 1,.step (.call name [] [0,1,3,2] []) 2 3,.ret true,.ret false]

structure Layout (p : Checked) (q : CheckedProc) (b : Bool) where
  target : Target p
  body : Body q (code target.name b) 1
  reader : Step.Layout p target.proc

def inspect (p : Checked) (q : CheckedProc) (b : Bool) : Option (Layout p q b) := do
  let t ← target p q 1
  return ⟨t,(← body? q (code t.name b) 1).down,← Step.inspect p t.proc⟩

def args (v : Arena) (x : Interval) (s : Paths) (val : Option Value) :=
  #[ref v.object,some (image v x s),val]

theorem worker (g : Layout p q b) (ok : Ready v x s) :
    ∃ cost out, Returns p pol cost (Machine.frame q (args v x s none)) m (useful x)
      (args v (x.next b) out (pair v x b)) m ∧ Ready v (x.next b) out ∧ Shift.Update s out x b := by
  let a := (Bank.empty.set 0 (ref v.object)).set 1 (some (image v x s))
  obtain ⟨_,out,ran,pos,cp⟩ := Step.worker (m:=m) (pol:=pol) g.reader ok b
  have result : ∃ cost, Returns p pol cost (Machine.frame q (args v x s none)) m (useful x)
      (args v (x.next b) out (pair v x b)) m := by
    let y := x.next b
    let val := pair v x b
    apply StructuralKeys.Owned.returns
    refine Produces.start g.body (n:=4) (s:=a) ?_ rfl
    refine At.write (g.body.site 0) 3 (dir b) rfl ?_
    refine At.call g.target (g.body.site 1) (fun z => (z.set 1 (some (image v y out))).set 2 val) ran rfl
      (by exact Nat.le_refl 4) (restore_pair (by simp) (by simp) rfl) ?_
    cases useful x
    · exact At.finish (g.body.site 3) (args v y out val) rfl ⟨rfl,rfl,rfl⟩
    · exact At.finish (g.body.site 2) (args v y out val) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨cost,done⟩ := result
  exact ⟨cost,out,done,pos,cp⟩

end Reader

end Range

end ViveProofs.Libraries.BTree
