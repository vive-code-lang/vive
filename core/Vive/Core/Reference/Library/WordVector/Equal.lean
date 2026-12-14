-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Body

namespace Vive.Core.Reference.Library.WordVector.Equal
open Machine

def code : List Instr :=
  [.step (.scalar 3 (.project 0 ⟨true,[]⟩)) 1 1,
   .step (.scalar 4 (.project 1 ⟨true,[]⟩)) 2 2,
   .step (.select .eq 2 (.reg 3) (.reg 4) (.lit 1) (.lit 0)) 3 3,
   .ret true]

def args (x y w : UInt64) : Slots := #[some (.reference (.word x)),some (.reference (.word y)),word w]

theorem compares (h : Body q code 2) (x y : UInt64) :
    Returns p pol 4 (frame q (args x y 1)) m true (args x y (if x == y then 1 else 0)) m := by
  let s := args x y 1 ++ #[none,none]
  let t := s.set! 3 (word x)
  let u := t.set! 4 (word y)
  let w : UInt64 := if x == y then 1 else 0
  let v := u.set! 2 (word w)
  have left : runOp pol s m (.scalar 3 (.project 0 ⟨true,[]⟩)) = .ok ⟨true,t,m⟩ := rfl
  have right : runOp pol t m (.scalar 4 (.project 1 ⟨true,[]⟩)) = .ok ⟨true,u,m⟩ := rfl
  have cmp : runOp pol u m (.select .eq 2 (.reg 3) (.reg 4) (.lit 1) (.lit 0)) = .ok ⟨true,v,m⟩ := by
    have a : readArg u (.reg 3) = .ok x := rfl
    have b : readArg u (.reg 4) = .ok y := rfl
    have lit (i) : readArg u (.lit i) = .ok i := rfl
    by_cases eq : x = y <;> simp [runOp,a,b,lit,IR.Cmp.eval,bind,Except.bind,pure,Except.pure,v,w,eq]
  rw [frame,entry_vacant_locals h.vacant]
  exact ⟨v,(step (h.site 0) left).trans ((step (h.site 1) right).trans ((step (h.site 2) cmp).trans
    (ret (h.site 3)))),rfl⟩

end Vive.Core.Reference.Library.WordVector.Equal
