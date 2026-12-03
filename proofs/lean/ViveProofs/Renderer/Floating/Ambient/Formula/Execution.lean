-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Ambient.Formula.Install
import ViveProofs.Renderer.Floating.Ambient.File

/-!
# Observations of a complete emitted ambient formula call

The original source declaration and its parsed C function have
exactly the same provider responses under the chosen environment.
Both start with the same typed inputs. Preflight refusal preserves
all storage and host state. On success the returned group is
installed in declaration order, with all other objects preserved.
-/

namespace ViveProofs.Renderer.Floating.Ambient.Formula

open Vive.IEEE.Ambient.Formula (Program Host)
open Vive.Core.Reference (Effect Memory)
open Vive.Core.Reference.Ambient.Formula (oracle)
open Vive.C.Floating.Ambient.Formula (Function)
open Vive.C.Scalar (Store)
open Vive.Core.Native.FloatingC.Ambient.Formula (Certificate)
open Arithmetic.Ambient.Formula (frame_unique returned returned_frame preflight)

variable (c : Certificate p texts name sym) (host : Host σ)

theorem effects_iff (ready : Ready c.program args store xs) :
    c.adapter.Run host store before ok next after ↔ ∃ result, c.program.Exec host xs before result after ∧
      result.isSome = ok ∧ updated store c.program result = next := by
  have inputs : c.adapter.program.inputs = c.program.inputs := by rw [c.body]; rfl
  have pub (result) : Vive.C.Floating.Ambient.Formula.publishAll store c.adapter.program result =
      Vive.C.Floating.Ambient.Formula.publishAll store c.program result := by
    rw [c.body]; cases result <;> rfl
  constructor
  · rintro ⟨ys,out,src,h,status,done⟩
    rw [inputs,ready.physical] at src
    cases Option.some.inj src
    have exec := (execution_iff c).mp h
    rw [pub,published ready exec] at done
    exact ⟨out,exec,status,Option.some.inj done⟩
  · rintro ⟨out,exec,status,rfl⟩
    exact ⟨xs,out,by rw [inputs,ready.physical],(execution_iff c).mpr exec,status,by rw [pub,published ready exec]⟩

def resumed (p : Program) (store : Store) (out : Effect) := updated store p (returned p out)

theorem run_iff (ready : Ready c.program args store xs) (mem : Memory) :
    c.adapter.Run host store before ok next after ↔ ∃ out,
      oracle host (.ambient c.op) args mem before out after ∧ out.ok = ok ∧ resumed c.program store out = next := by
  rw [effects_iff c host ready]
  constructor
  · rintro ⟨v,exec,status,rfl⟩
    exact ⟨_,⟨_,xs,v,c.operation,ready.logical,exec,rfl⟩,status,by simp [resumed, returned_frame exec]⟩
  · rintro ⟨_,⟨program,ys,v,src,load,exec,rfl⟩,status,rfl⟩
    cases Option.some.inj (c.operation.symm.trans src)
    cases frame_unique ready.valid exec.1 (ready.logical.symm.trans load)
    exact ⟨v,exec,status,by simp [resumed,returned_frame exec]⟩

theorem refusal (h : Function.Run a host store before false next after) : next = store ∧ after = before := by
  obtain ⟨_,v,_,exec,no,pub⟩ := h
  cases v <;> try contradiction
  exact ⟨(Option.some.inj pub).symm,((preflight host a.program).mp exec.2).2⟩

theorem frame_effect (ready : Ready c.program args store xs) (h : c.adapter.Run host store before ok next after)
    (other : i < c.program.inputs.length ∨ c.program.inputs.length + c.program.outputs.length ≤ i) :
    next i = store i := by
  obtain ⟨out,_,_,rfl⟩ := (effects_iff c host ready).mp h
  cases out with
  | none => rfl
  | some => exact install_other other

end ViveProofs.Renderer.Floating.Ambient.Formula
