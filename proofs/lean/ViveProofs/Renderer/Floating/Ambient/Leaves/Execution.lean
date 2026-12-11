-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Ambient.Catalog
import Vive.Core.Reference.Ambient.Service
import ViveProofs.Renderer.Floating.Ambient.Half
import ViveProofs.Renderer.Floating.Ambient.Formula.Execution

/-!
# An ambient handler in an emitted worker collection

The ordered live inputs of the source frame agree with the
physical objects. Every declared result starts vacant in Core
and has a writable C object. For a single instruction and a
formula group alike, the handler selected by its C symbol has
exactly the ordinary responses of the source provider, including
the caller's observed store and final environment state.
-/

namespace ViveProofs.Renderer.Floating.Ambient.Leaves

open Vive.C.Floating.Ambient (Handler capture)
open Vive.C.Scalar (Store)
open Vive.Core.Reference (Slots Effect Memory)
open Vive.Core.Reference.Ambient (serve)
open Vive.Core.Reference.Ambient.Formula (packed)
open Vive.Core.Native.FloatingC.Ambient (Leaf)
open Vive.IEEE.Ambient (Supplied)
open Vive.IEEE.Ambient.Formula (Host)

def initial (h : Handler) (xs : List UInt64) : Slots :=
  (packed h.inputs xs ++ List.replicate h.outputs.length none).toArray

structure Ready (h : Handler) (args : Slots) (store : Store) (xs : List UInt64) : Prop where
  valid : Supplied h.inputs xs
  logical : args = initial h xs
  physical : capture store 0 h.inputs = some xs
  writable : Formula.Writable store h.inputs.length h.outputs

theorem single_ready (r : Ready (.single a) args store xs) : Ambient.Ready a.operation args store xs :=
  ⟨(Arithmetic.Ambient.frame_iff _).mpr ⟨r.valid,r.logical⟩,r.physical,r.writable 0 _ rfl⟩

theorem formula_ready (r : Ready (.formulas a) args store xs) (eq : a.program = src.normal) :
    Formula.Ready (src : Vive.IEEE.Ambient.Formula.Program) args store xs := by
  obtain ⟨fit,decl,load,out⟩ := r
  simp only [initial,Handler.inputs,Handler.outputs,eq] at fit decl load out
  exact ⟨fit,decl,load,out⟩

def resumed (h : Handler) (store : Store) (out : Effect) :=
  match h with
  | .cast a => Half.resumed a.method store out
  | .single a => Ambient.resumed a.operation store out
  | .formulas a => Formula.resumed a.program store out

theorem run_iff (c : Leaf p ts name sym) (host : Host σ) (mem : Memory)
    (ready : Ready c.handler args store xs) :
    c.handler.Run host store start ok next stop ↔ ∃ out,
      serve host (.ambient c.op) args mem start out stop ∧ out.ok = ok ∧ resumed c.handler store out = next := by
  cases c with
  | single a =>
    simp only [Leaf.handler,Leaf.op,Handler.Run,resumed,Vive.Core.Reference.Ambient.single host a.operation]
    exact Ambient.run_iff a _ mem (single_ready ready)
  | cast _ _ a =>
    simp only [Leaf.handler,Leaf.op,Handler.Run,resumed,Vive.Core.Reference.Ambient.cast16 host a.operation]
    exact Half.run_iff a mem ready.valid ready.logical ready.physical ready.writable
  | formulas absent a =>
    simp only [Leaf.handler,Leaf.op,Handler.Run,resumed,Vive.Core.Reference.Ambient.formulas host a.operation,a.body]
    exact Formula.run_iff a host (formula_ready ready a.body) mem

theorem refused (h : Handler.Run handler host store before false next after) :
    next = store ∧ after = before := by
  cases handler with
  | cast => exact Half.refusal h
  | single => exact Ambient.refusal h
  | formulas => exact Formula.refusal host h

theorem frame_effect (c : Leaf p ts name sym) (h : c.handler.Run host store before ok next after)
    (ready : Ready c.handler args store xs) (other : i < c.handler.inputs.length ∨
      c.handler.inputs.length + c.handler.outputs.length ≤ i) : next i = store i := by
  cases c with
  | single a =>
    simp only [Leaf.handler,Handler.inputs,Handler.outputs,List.length_singleton] at other
    exact Ambient.frame_effect h (by omega)
  | cast _ _ a => exact Half.outside ready.physical ready.writable h other
  | formulas _ a =>
    simp only [Leaf.handler,Handler.inputs,Handler.outputs,a.body] at other
    exact Formula.frame_effect a host (formula_ready ready a.body) h other

end ViveProofs.Renderer.Floating.Ambient.Leaves
