-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Plain.Evaluation

/-! The complete scalar store after one unconditional assignment. -/
namespace ViveProofs.Renderer.Plain
open Vive.Core

open Arithmetic Native
open Vive.C.Scalar
open ScalarC.Plain (expression? Compatible block)
open Vive.C (label)

abbrev lookup (addr : Address) (store : Store) := (State.enter [] store).lookup addr

def effect (addr : Address) (store : Store) (p : Place) (ty : CType) (yes : String) (n : Int) : Exit :=
  ⟨yes,put store (addr p) ⟨ty,some n,true⟩⟩

variable {addr : Address} {store : Store} {op : IntOp} {args : ScalarC.Operands} {ty : CType}
variable {dst : Place} {rhs : Expr} {a b n : Int} {old : Option Int}

theorem action (calc_ : Stores (lookup addr store) rhs ty n) (slot : store (addr dst) = some ⟨ty,old,true⟩) :
    (block dst rhs yes).exec addr store = some (effect addr store dst ty yes n) := by
  obtain ⟨v,evaluated,value⟩ := calc_
  simp [lookup,State.enter] at evaluated
  simp [Fragment.exec_specified,block,execute,executeWith,Action.exec,evaluated,State.enter,State.write,State.lookup,
    slot,guard,value,effect]

theorem runs (sel : expression? op args.left args.right = some rhs) (shape : Compatible op)
    (target : op.fn.compares = false → ty = .fixed op.dst.rep)
    (left : Eval (lookup addr store) (.cast (.fixed op.src) args.left) (.fixed op.src) a)
    (right : Eval (lookup addr store) (.cast (.fixed op.rightRep) args.right) (.fixed op.rightRep) b)
    (slot : store (addr args.dst) = some ⟨ty,old,true⟩) :
    ∃ n, meaning op a b = some n ∧ (block args.dst rhs yes).exec addr store = some (effect addr store args.dst ty yes n) := by
  obtain ⟨n,answer,read_⟩ := evaluates sel shape target left right
  exact ⟨n,answer,action read_ slot⟩

end ViveProofs.Renderer.Plain
