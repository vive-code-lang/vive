-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Plain.Block
import ViveProofs.Renderer.Plain.Readback

/-! Universal parsing and execution of rendered typed integers.
    The checked and unconditional validators cover complementary
    instruction forms. The latter writes the mathematical value in
    one assignment and transfers to the success continuation. -/
namespace ViveProofs.Renderer.Plain
open Vive.Core

open Arithmetic Native
open Vive.C.Scalar
open ScalarC.Plain (Compatible)
open Vive.C (label)
variable {addr : Address} {store : Store} {op : IntOp} {args : ScalarC.Operands} {ty : CType} {a b : Int}

/-- Any instance of the generic emitter writes exactly the mathematical
    result to its physical home and advances to the success label.
    The claim allows the destination to share an operand's address. -/
theorem compiled (plain : op.fn.checked = false) (shape : Compatible op)
    (src : (ScalarC.homes e).operands x y i = some args)
    (target : op.fn.compares = false → ty = .fixed op.dst.rep)
    (left : Eval (lookup addr store) (.cast (.fixed op.src) args.left) (.fixed op.src) a)
    (right : Eval (lookup addr store) (.cast (.fixed op.rightRep) args.right) (.fixed op.rightRep) b)
    (slot : store (addr args.dst) = some ⟨ty,old,true⟩) :
    ∃ stmt n, Instructions.emitOp e plans pc (.scalar i (.integer op x y)) yes no mode gate fits32 = .ok stmt ∧
      meaning op a b = some n ∧ ∀ uses,
      execText (Statement.plain uses stmt) addr store = some (effect addr store args.dst ty (label yes) n) := by
  obtain ⟨stmt,args₂,rhs,emit,inputs,sel,parse⟩ := issued (e := e) (plans := plans) (pc := pc)
    (dst := i) (x := x) (y := y) (yes := yes) (no := no) (body := mode) (gate := gate) (narrow := fits32) plain
  cases Option.some.inj (src.symm.trans inputs)
  obtain ⟨n,answer,computed⟩ := runs (yes := label yes) sel shape target left right slot
  refine ⟨stmt,n,emit,answer,fun uses => ?_⟩
  rw [execText,(parse uses).parse]
  exact computed

end ViveProofs.Renderer.Plain
