-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Ambient.Reader
import Vive.C.Floating.Ambient.Storage
import ViveProofs.Arithmetic.Ambient.Domains
import ViveProofs.Renderer.Floating.Ambient.Actions

/-!
# Provider equivalence for a physical numeric C call

A certificate identifies the primitive in the selected Core graph
and in the actual C definition. The typed input frame and C parameter
objects supply the same wire operands. Each ordinary return of the
parsed C function corresponds to a source provider response with
the same exit and host state. Its only possible C write is through
the declared result pointer, and the Core memory is preserved.
-/

namespace ViveProofs.Renderer.Floating.Ambient

open Vive.IEEE.Ambient
open Vive.Core.Reference (Slots Memory Effect)
open Vive.Core.Reference.Ambient
open Vive.Core.Native.FloatingC.Ambient (Certificate)
open Vive.C.Scalar (Store)
open Vive.C.Floating.Ambient
open Arithmetic.Ambient

variable {a : Adapter}

structure Ready (op : Instruction) (args : Slots) (store : Store) (xs : List UInt64) : Prop where
  logical : inputs op.inputs args.toList = some xs
  physical : capture store 0 op.inputs = some xs
  writable : ∃ bits, store op.inputs.length = some ⟨storage op.output,bits,true⟩

private theorem writes (ready : Ready op args store xs) (fit : FitsResult op.output value) :
    publish store op.output op.inputs.length value = some (updated store op.output op.inputs.length value) := by
  cases value with
  | none => rfl
  | some x =>
    obtain ⟨bits,cell⟩ := ready.writable
    simp [publish, guard, cell, fit x rfl, updated]

def resumed (op : Instruction) (store : Store) (out : Effect) :=
  updated store op.output op.inputs.length (returned op out.slots)

theorem effects_iff (c : Certificate p texts name sym) (env : Environment σ)
    (ready : Ready c.adapter.operation args store xs) :
    c.adapter.Run env store before ok next after ↔ ∃ result, c.adapter.operation.Exec env xs before result after ∧
      result.isSome = ok ∧ updated store c.adapter.operation.output c.adapter.operation.inputs.length result = next := by
  constructor
  · rintro ⟨ys,v,src,h,status,done⟩
    cases Option.some.inj (ready.physical.symm.trans src)
    have exec := (execution_iff _ c.checked ..).mp h
    exact ⟨v,exec,status,Option.some.inj ((writes ready (result_fit exec)).symm.trans done)⟩
  · rintro ⟨v,exec,status,rfl⟩
    exact ⟨xs,v,ready.physical,(execution_iff _ c.checked ..).mpr exec,status,writes ready (result_fit exec)⟩

theorem run_iff (c : Certificate p texts name sym) (env : Environment σ) (mem : Memory)
    (ready : Ready c.adapter.operation args store xs) :
    c.adapter.Run env store before ok next after ↔ ∃ out,
      oracle env (.ambient c.op) args mem before out after ∧ out.ok = ok ∧ resumed c.adapter.operation store out = next := by
  rw [effects_iff c env ready]
  constructor
  · rintro ⟨v,exec,status,rfl⟩
    exact ⟨_,⟨_,xs,v,c.operation,ready.logical,exec,rfl⟩,status,by simp [resumed, returned_frame (result_fit exec)]⟩
  · rintro ⟨_,⟨op,ys,v,src,load,exec,rfl⟩,status,rfl⟩
    cases Option.some.inj (c.operation.symm.trans src)
    cases Option.some.inj (ready.logical.symm.trans load)
    exact ⟨v,exec,status,by simp [resumed, returned_frame (result_fit exec)]⟩

theorem oracle_memory (h : oracle env leaf args mem before out after) : out.mem = mem := by
  cases leaf <;> try contradiction
  obtain ⟨_,_,_,_,_,_,rfl⟩ := h
  rfl

theorem refusal (h : a.Run env store before false next after) : next = store ∧ after = before := by
  obtain ⟨_,v,_,⟨_,_,_,run⟩,status,pub⟩ := h
  cases v <;> try contradiction
  cases run
  exact ⟨(Option.some.inj pub).symm,rfl⟩

theorem frame_effect (h : a.Run env store before ok next after) (other : i ≠ a.operation.inputs.length) :
    next i = store i := by
  obtain ⟨_,v,_,_,_,pub⟩ := h
  cases v with
  | none => exact congrFun (Option.some.inj pub).symm i
  | some x =>
    obtain ⟨_,_,pub⟩ := Option.bind_eq_some.mp pub
    obtain ⟨_,_,pub⟩ := Option.bind_eq_some.mp pub
    rw [← Option.some.inj pub]
    simp [Vive.C.Scalar.put, Ne.symm other]

end ViveProofs.Renderer.Floating.Ambient
