-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Body

/-! Encoding of both generated comparisons through shared word loans. -/
namespace Vive.Core.Reference.Library.WordVector
open Machine

inductive Comparison where
  | equal
  | order

namespace Comparison

def op : Comparison → Op
  | .equal => .select .eq 2 (.reg 3) (.reg 4) (.lit 1) (.lit 0)
  | .order => .bin .order 2 (.reg 3) (.reg 4)

def answer (x y : UInt64) : Comparison → UInt64
  | .equal => if x == y then 1 else 0
  | .order => IR.Bin.order.eval x y

def code (k : Comparison) : List Instr :=
  [.step (.scalar 3 (.project 0 ⟨true,[]⟩)) 1 1,
   .step (.scalar 4 (.project 1 ⟨true,[]⟩)) 2 2,
   .step k.op 3 3,.ret true]

def args (x y w : UInt64) : Slots := #[some (.reference (.word x)),some (.reference (.word y)),word w]

theorem compares (k : Comparison) (h : Body q k.code 2) (x y initial : UInt64) :
    Returns p pol 4 (frame q (args x y initial)) m true (args x y (k.answer x y)) m := by
  let s := args x y initial ++ #[none,none]
  let t := s.set! 3 (word x)
  let u := t.set! 4 (word y)
  let v := u.set! 2 (word (k.answer x y))
  have left : runOp pol s m (.scalar 3 (.project 0 ⟨true,[]⟩)) = .ok ⟨true,t,m⟩ := rfl
  have right : runOp pol t m (.scalar 4 (.project 1 ⟨true,[]⟩)) = .ok ⟨true,u,m⟩ := rfl
  have cmp : runOp pol u m k.op = .ok ⟨true,v,m⟩ := by
    cases k
    · have a : readArg u (.reg 3) = .ok x := rfl
      have b : readArg u (.reg 4) = .ok y := rfl
      have lit (i) : readArg u (.lit i) = .ok i := rfl
      by_cases eq : x = y <;> simp [op,runOp,a,b,lit,IR.Cmp.eval,bind,Except.bind,pure,Except.pure,v,answer,eq]
    · rfl
  rw [frame,entry_vacant_locals h.vacant]
  exact ⟨v,(step (h.site 0) left).trans ((step (h.site 1) right).trans ((step (h.site 2) cmp).trans
    (ret (h.site 3)))),rfl⟩

end Comparison
end Vive.Core.Reference.Library.WordVector
