-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Ambient.Leaves.Exit
import Vive.Core.Native.FloatingC.Hosted.Catalog

/-!
# Logical slot layout of numerical provider responses

The source oracle accepts a filled row of typed inputs and vacant
result positions. Each reply preserves the input row. Successful
responses publish a fitted row in order, and refusal leaves those
positions vacant. Both primitive and grouped operations use this
layout independently of the emitted C adapter.
-/

namespace ViveProofs.Renderer.Floating.Hosted

open Vive.Core Reference
open Vive.IEEE.Ambient (Instruction)
open Reference.Ambient (instruction? serve)
open Native.FloatingC.Hosted (signature?)
open Ambient.Leaves (Fit packet)

def Rows (op : AmbientOp) (args : Slots) (mem : Memory) (out : Effect) :=
  ∃ ins outs xs ys, signature? op = some (ins,outs) ∧ Vive.IEEE.Ambient.Supplied ins xs ∧ Fit outs ys ∧
    args = packet ins outs xs none ∧ out = ⟨ys.isSome,packet ins outs xs ys,mem⟩

theorem serves_rows (reply : serve host (.ambient op) args m state out final) : Rows op args m out := by
  cases spec : instruction? op with
  | some inst =>
    rw [Reference.Ambient.single host spec] at reply
    obtain ⟨_,xs,val,got,loaded,exec,rfl⟩ := reply
    cases Option.some.inj (spec.symm.trans got)
    have shape : signature? op = some (inst.inputs,[inst.output]) := by simp [signature?,spec]
    obtain ⟨fit,entry⟩ := Arithmetic.Ambient.inputs_iff.mp loaded
    have ready : args = packet inst.inputs [inst.output] xs none := by
      simpa [packet,Reference.Ambient.Formula.packed,Reference.Ambient.Formula.resultSlots] using congrArg List.toArray entry
    cases val with
    | none => exact ⟨_,_,xs,none,shape,fit,(by intro vs bad; contradiction),ready,rfl⟩
    | some v =>
      refine ⟨_,_,xs,some [v],shape,fit,?_,ready,rfl⟩
      intro vs eq
      cases Option.some.inj eq
      exact ⟨Arithmetic.Ambient.result_fit exec _ rfl,True.intro⟩
  | none =>
    cases half : Reference.Ambient.Half.cast? op with
    | some c =>
      rw [Reference.Ambient.cast16 host half] at reply
      obtain ⟨a,xs,ys,got,rfl,run,rfl⟩ := reply
      have shape : signature? op = some (a.inputs,a.outputs) := by simp [signature?,spec,got]
      refine ⟨_,_,xs,ys,shape,run.1,?_,rfl,rfl⟩
      rintro _ rfl
      exact Arithmetic.Ambient.Half.output_fit run
    | none =>
      simp only [serve,spec,half,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at reply
      obtain ⟨a,xs,ys,got,rfl,run,rfl⟩ := reply
      have shape : signature? op = some (a.inputs,a.outputs) := by simp [signature?,spec,half,got]
      refine ⟨_,_,xs,ys,shape,run.1,?_,rfl,rfl⟩
      rintro vs rfl
      exact Arithmetic.Ambient.Formula.output_fit run

end ViveProofs.Renderer.Floating.Hosted
