-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Linear
import Vive.Core.Optimize.Loops.IterationProof
import ViveProofs.Renderer.Motion.Facts

/-! Interpret a private affine equation over the two physical word
    cells. Rebasing and advancing the offset are equalities in the
    uint64_t ring, including counter and product wraparound. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
open Words (number)
variable {a : Address} {s : Store}

theorem rebase_eval (f : Linear) (x step : UInt64) : (f.rebase step).eval (x+step) = f.eval x := by
  simp only [Linear.eval,Linear.rebase]
  rw [← Vive.Core.Loops.Motion.advance_linear,UInt64.add_assoc,UInt64.sub_add_cancel]

theorem advance_eval (f : Linear) (x delta : UInt64) : (f.advance delta).eval x = f.eval x + delta := by
  simp only [Linear.eval,Linear.advance,UInt64.add_assoc]

theorem constant (v : UInt64) : (literal v).eval env = some (number v) := by
  rw [literal,Expr.eval,if_pos (word_range v)]

theorem coefficient (f : Linear) (x : UInt64) (base : s (a f.base) = some (cell x)) :
    f.expr.eval (get a s) = some (number (f.eval x)) := by
  have product : (Expr.binary .mul (.load (.outer f.base)) (literal f.scale)).eval (get a s) =
      some (number (f.scale*x)) := by
    rw [Expr.eval,load base,constant,UInt64.mul_comm]
    exact Words.mul x f.scale
  rw [Linear.expr,Expr.eval,product,constant]
  exact Words.add _ _

def Evaluated (f : Linear) (a : Address) (s : Store) :=
  ∃ v, s (a f.base) = some (cell v) ∧ s (a f.key) = some (cell (f.eval v))

theorem equation (f : Linear) : Stored a s f.memo ↔ Evaluated f a s := by
  constructor
  · intro stored
    obtain ⟨x,hx⟩ := stored.full f.base List.mem_cons_self
    obtain ⟨y,hy,got⟩ := stored.value
    have eq := Option.some.inj (got.symm.trans (coefficient f x hx))
    have same : y = f.eval x := UInt64.toNat_inj.mp (Int.ofNat_inj.mp (congrArg Number.val eq))
    exact ⟨x,hx,same ▸ hy⟩
  · rintro ⟨x,hx,hy⟩
    refine ⟨?_,_,hy,coefficient f x hx⟩
    change Full a s [f.base]
    simp only [Full,List.mem_singleton,forall_eq]
    exact ⟨x,hx⟩

theorem sum (value : s (a p) = some (cell v)) (delta : UInt64) :
    (Expr.binary .add (.load (.outer p)) (literal delta)).eval (get a s) = some (number (v+delta)) := by
  rw [Expr.eval,load value,constant]
  exact Words.add v delta

end ViveProofs.Renderer.Motion
