-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Boolean.Syntax
import ViveProofs.Renderer.Boolean.Computation

/-! Rendering a boolean literal, XOR or conversion to a word
    preserves the source value and writes it to the expected object. -/
namespace ViveProofs.Renderer.Boolean
open Vive.Core

open Native Reference
open ScalarC.Boolean (supported value)
open Vive.C.Scalar
open Vive.C (label)

variable {e : Emitter} {dst : Nat} {op : ScalarInstr} {addr : Address} {store : Store}

/-- Recover the value directly from the actual rendered assignment,
    assuming its named C objects hold the reference inputs. -/
theorem compiled (form : supported op) (live : Inputs (ScalarC.homes e).place slots (Plain.lookup addr store) dst op)
    (loc : (ScalarC.homes e).place dst = some p) (writable : store (addr p) = some ⟨resultType op,old,true⟩) :
    ∃ stmt b, Instructions.emitOp e plans pc (.scalar dst op) yes no mode gate narrow = .ok stmt ∧
      scalarResult slots op = .ok (some (.word (intWord (value b)))) ∧
      ∀ uses, execText (Statement.plain uses stmt) addr store = some (Plain.effect addr store p (resultType op) (label yes) (value b)) := by
  obtain ⟨stmt,p_,rhs,ty,emit,found,shape,text⟩ := issued (e := e) (plans := plans) (pc := pc)
    (dst := dst) (yes := yes) (no := no) (mode := mode) (gate := gate) (narrow := narrow) form
  cases Option.some.inj (loc.symm.trans found)
  obtain ⟨b,src,result⟩ := computes shape live
  rw [output shape] at result
  refine ⟨stmt,b,emit,src,fun uses => ?_⟩
  rw [execText,(text uses).parse]
  exact Plain.action result writable

end ViveProofs.Renderer.Boolean
