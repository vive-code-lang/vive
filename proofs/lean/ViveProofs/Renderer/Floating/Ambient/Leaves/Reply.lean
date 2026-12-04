-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Ambient.Leaves.Arguments

/-!
# Common response row of a numeric or expression handler

Both kinds of handler produce a complete typed result row on
success. On refusal each outgoing slot stays vacant. The same row
determines the source slots and the updates visible in the C
store, retaining the original inputs and the Core heap.
-/

namespace ViveProofs.Renderer.Floating.Ambient.Leaves

open Vive.IEEE.Ambient (Supplied)
open Vive.Core.Reference (Slots Effect Memory)
open Vive.Core.Reference.Ambient (serve)
open Vive.Core.Native.FloatingC.Ambient (Leaf)
open Vive.C.Floating.Ambient (Handler)
open Vive.C.Scalar (Store)

def Reply (h : Handler) (m : Memory) (xs : List UInt64) (store : Store) (out : Effect) :=
  ∃ ws, Fitted h ws ∧ out = ⟨ws.isSome,slots h xs ws,m⟩ ∧ resumed h store out = installed h store ws

theorem response (c : Leaf p ts name sym) (r : Ready c.handler args store xs)
    (step : serve host (.ambient c.op) args mem start out stop) : Reply c.handler mem xs store out := by
  cases c with
  | single a =>
    simp only [Leaf.op, Vive.Core.Reference.Ambient.single host a.operation] at step
    obtain ⟨instr,raw,v,method,loaded,exec,rfl⟩ := step
    cases Option.some.inj (a.operation.symm.trans method)
    cases Option.some.inj ((single_ready r).logical.symm.trans loaded)
    have fit := Arithmetic.Ambient.result_fit exec
    have eq := Arithmetic.Ambient.returned_frame (xs := xs) fit
    cases v with
    | none =>
      refine ⟨none,(fun _ bad => by contradiction),rfl,?_⟩
      simp only [Leaf.handler,resumed,Ambient.resumed,eq]; rfl
    | some w =>
      refine ⟨some [w],?_,rfl,?_⟩
      · intro ys h
        cases Option.some.inj h
        exact ⟨fit w rfl,True.intro⟩
      · simp only [Leaf.handler,resumed,Ambient.resumed,eq]; rfl
  | cast _ _ a =>
    simp only [Leaf.op,Vive.Core.Reference.Ambient.cast16 host a.operation] at step
    obtain ⟨_,input,v,method,loaded,exec,rfl⟩ := step
    cases Option.some.inj (a.operation.symm.trans method)
    cases Arithmetic.Ambient.Half.frame_unique r.valid exec.1 (r.logical.symm.trans loaded)
    have eq := Arithmetic.Ambient.Half.returned_frame (mem := mem) exec
    refine ⟨v,?_,rfl,?_⟩
    · rintro _ rfl
      exact Arithmetic.Ambient.Half.output_fit exec
    · simp only [Leaf.handler,resumed,Half.resumed,eq]
      cases v <;> rfl
  | formulas no a =>
    simp only [Leaf.op,Vive.Core.Reference.Ambient.formulas host a.operation] at step
    obtain ⟨program,raw,v,method,loaded,exec,rfl⟩ := step
    cases Option.some.inj (a.operation.symm.trans method)
    have src := formula_ready r a.body
    cases Arithmetic.Ambient.Formula.frame_unique src.valid exec.1 (src.logical.symm.trans loaded)
    have eq := Arithmetic.Ambient.Formula.returned_frame (mem := mem) exec
    simp only [Leaf.handler]
    have ins : (Handler.formulas a.adapter).inputs = a.program.inputs := by simp only [Handler.inputs,a.body]; rfl
    have outs : (Handler.formulas a.adapter).outputs = a.program.outputs := by simp only [Handler.outputs,a.body]; rfl
    refine ⟨v,?_,?_,?_⟩
    · rintro ys rfl
      rw [outs]
      exact Arithmetic.Ambient.Formula.output_fit exec
    · simp [slots,ins,outs,Vive.Core.Reference.Ambient.Formula.frame]
    · change Formula.resumed a.adapter.program store _ = _
      rw [a.body]
      change Formula.updated store a.program (Arithmetic.Ambient.Formula.returned a.program _) = _
      rw [eq]
      cases v <;> simp [installed,Formula.updated,ins,outs]

theorem retained_input (r : Ready h args store xs) (reply : Reply h mem xs store out) (i : Nat)
    (hi : i < h.inputs.length) : out.slots[i]? = args[i]? := by
  obtain ⟨_,_,rfl,_⟩ := reply
  rw [r.logical]
  exact retained r.valid hi

theorem returned_size (r : Ready h args store xs) (reply : Reply h mem xs store out) :
    out.slots.size = (ports h).length := by
  obtain ⟨_,fit,rfl,_⟩ := reply
  exact slots_size r.valid fit

theorem returned_memory (reply : Reply h m xs store out) : out.mem = m := by
  obtain ⟨_,_,rfl,_⟩ := reply
  rfl

end ViveProofs.Renderer.Floating.Ambient.Leaves
