-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.Step.Worker

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable

open Traversal Range Entry

namespace Reader

def code (name : String) (b : Bool) : List Instr :=
  [.step (.set 3 (.lit (dir b))) 1 1,.step (.call name [] [0,3,1,2] []) 2 3,.ret true,.ret false]

structure Layout (p : Checked) (q : CheckedProc) (b : Bool) where
  target : Target p
  body : Body q (code target.name b) 1
  reader : Mutable.Step.Layout p target.proc

def inspect (p : Checked) (q : CheckedProc) (b : Bool) : Option (Layout p q b) := do
  let t ← target p q 1
  return ⟨t,(← body? q (code t.name b) 1).down,← Mutable.Step.inspect p t.proc⟩

theorem worker (g : Layout p q b) (ok : Ready v x s) :
    ∃ cost out, Returns p pol cost (Machine.frame q (args v x s)) m (useful x)
      (nextOut v x s b out) m ∧ Ready v (x.next b) out ∧ Shift.Update s out x b := by
  let a := Bank.empty.set 0 (some (iterator v x s))
  obtain ⟨_,out,ran,pos,cp⟩ := Mutable.Step.worker (m:=m) (pol:=pol) g.reader ok b
  have result : ∃ cost, Returns p pol cost (Machine.frame q (args v x s)) m (useful x) (nextOut v x s b out) m := by
    let item := ticketOf v (x.next b) out (x.rank b)
    let val := v.value (x.rank b)
    apply StructuralKeys.Owned.returns
    refine Produces.start g.body (n:=4) (s:=a) ?_ rfl
    refine At.write (g.body.site 0) 3 (dir b) rfl ?_
    by_cases h : x.live <;> simp only [useful,h,decide_true,decide_false,Mutable.Step.result,nextOut,if_true,if_false] at ran ⊢
    · refine At.call g.target (g.body.site 1) (fun z => ((z.set 0 none).set 1 (some item)).set 2 (some val)) ran rfl
        (by exact Nat.le_refl 4) (Resident.restore_three (by simp) (by simp) (by simp) rfl) ?_
      exact At.finish (g.body.site 2) #[none,some item,some val] rfl ⟨rfl,rfl,rfl⟩
    · refine At.call g.target (g.body.site 1) (·.set 0 (some (iterator v x s))) ran rfl
        (by exact Nat.le_refl 4) (restore_set (by simp) rfl) ?_
      exact At.finish (g.body.site 3) (args v x s) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨cost,done⟩ := result
  exact ⟨cost,out,done,pos,cp⟩

end Reader

end Mutable

end ViveProofs.Libraries.BTree
