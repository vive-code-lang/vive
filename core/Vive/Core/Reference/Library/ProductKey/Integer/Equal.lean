-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ProductKey.Integer.Model
import Vive.Core.Reference.Library.ProductKey.Integer.Fold

namespace Vive.Core.Reference.Library.ProductKey.Integer
open ContentKey Machine
variable {d : IntDomain} (x y : Integer d)

private def test (d : IntDomain) : Op := .scalar 3 (.integer ⟨.eq,d.rep,.word⟩ (.reg 5) (.reg 4))

private def comparing (d : IntDomain) : List Instr :=
  [.step (.scalar 4 (.project 0 ⟨true,[]⟩)) 1 1, .step (.scalar 5 (.project 1 ⟨true,[]⟩)) 2 2,
   .step (test d) 3 3, .step (.scalar 2 (.wordOfBool 3)) 4 4, .ret true]

private def answer := if ContentKey.same x y then (1:UInt64) else 0

private theorem compares (h : Body q (comparing d) 3) :
    Returns p pol 5 (frame q (pair x y 1)) m true (pair x y (answer x y)) m := by
  let a := pair x y 1 ++ #[none,some x.stored,none]
  let b := pair x y 1 ++ #[none,some x.stored,some y.stored]
  let row n := pair x y n ++ #[word (answer x y),some x.stored,some y.stored]
  have same : (d.rep.decode y.carrier == d.rep.decode x.carrier) = ContentKey.same x y :=
    Bool.eq_iff_iff.mpr (by rw [beq_iff_eq,agreement]; exact eq_comm)
  have eval : (IntOp.mk .eq d.rep .word).eval y.carrier x.carrier = some (answer x y) := by
    dsimp [IntOp.eval,answer]
    rw [same]
    split <;> rfl
  have check_ : runOp pol b m (test d) = .ok ⟨true,row 1,m⟩ := by
    rw [test,runOp,scalarResult,y.read (t:=b) (i:=5) rfl,x.read (t:=b) (i:=4) rfl]
    simp only [bind,Except.bind,pure,Except.pure,eval,Option.map]
    rfl
  rw [frame,entry_vacant_locals h.vacant]
  refine ⟨row (answer x y),?_,rfl⟩
  calc
    _ = run p pol q m 4 1 a := step (ok:=true) (h.site 0) rfl
    _ = run p pol q m 3 2 b := step (ok:=true) (h.site 1) rfl
    _ = run p pol q m 2 3 (row 1) := step (h.site 2) check_
    _ = run p pol q m 1 4 (row (answer x y)) := step (ok:=true) (h.site 3) rfl
    _ = _ := ret (h.site 4)

def equal? [DecidableEq Instr] (d : IntDomain) (p : Checked) (q : CheckedProc) :
    Option (Comparing (Integer d) p q) := do
  let c ← body? q (comparing d) 3
  return ⟨⟨5,0⟩,fun x y => compares x y c.down⟩

instance : Operations (Integer d) where
  digest? folding _ q := do
    let c ← body? q (Digest.code (Digest.kind folding) d.rep false) 2
    return ⟨⟨Digest.fuel false folding,0⟩,fun x s => Digest.computed c.down (.integer x.read) s⟩
  equal? := Integer.equal? d

end Vive.Core.Reference.Library.ProductKey.Integer
