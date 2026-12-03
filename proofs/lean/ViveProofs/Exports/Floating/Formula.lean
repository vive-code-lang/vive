-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Linked
import Vive.Core.Reference.Fuel
import ViveProofs.Arithmetic.Conversion.Library

/-!
# Numerical result laws at a mixed public C signature

A recovered formula can use word and typed floating operands,
and its result can be absent when the source refuses. The
selected graph's transformation and public wrapper preserve
this outcome. `known_iff` identifies the unique store at a
completed public return once a mathematical result has been
established at the source. Its source execution budget may
include nested ordinary calls.
-/

namespace ViveProofs.Exports.Floating

open Vive.Core Native Reference
open Vive.IEEE (Precision Raw)
open Native.FloatingC.Export (Public Signature parameters)
open Native.FloatingC.Workers (storage)
open Vive.C.Scalar (CType Store Status put)
open Vive.C.Floating (Worker Platform carrier)
open FrameOccupancy.Composition (Shaped layout Inputs)
open Renderer.Floating (representation initial fits_carrier)
open Vive.Compiler.RenderedFloating (SameParameters key)
open Vive.Compiler.Rendered (Path)
open Renderer.Optimization (Observation Completed)
open Vive.Compiler.Optimization (observed)
open Renderer.Floating (Requires canonical)

variable {c : Artifact source name product} {xs : List Datum}
open Renderer.Floating.Group (Paired issued_reference issued_unique)
open Arithmetic.Floating (Prediction Completion)

variable {dst : Nat} {caller : Store}
open Vive.Compiler.Correspondence.Conversion (Schema Verified inputs)

variable {val : Option Datum}

theorem Finished.unique (a : Finished p q policy m index xs v) (b : Finished p q policy m index xs w) : v = w := by
  obtain ⟨_, left, first, h⟩ := a
  obtain ⟨_, right, second, t⟩ := b
  have eq := Machine.exec_unique first second
  have ret : v.isSome = w.isSome ∧ left = right := Machine.Stop.returned.inj (congrArg Prod.fst eq)
  rw [ret.1, ret.2] at h
  exact h.unique t

theorem known_iff (link : Corresponds c policy m ctrl host xs dst caller)
    (known : Finished source c.original policy m c.call.arity xs result) :
    (∃ fuel, run c.call ctrl host xs dst caller fuel = .returned ok out) ↔ Published caller dst result ok out := by
  rw [link ok out]
  constructor
  · rintro ⟨v, pub, ran⟩
    rw [known.unique ran]
    exact pub
  · intro pub
    exact ⟨result, pub, known⟩

theorem arity {schema : Schema n} (form : Verified source c.original schema) : c.call.arity = n := by
  have e := Arithmetic.Conversion.arity form.interface
  have cap := arity_eq (source_modes c)
  omega

theorem typed {schema : Schema n} (form : Verified source c.original schema)
    (kinds : xs.map Datum.ty = List.replicate n schema.input) : Legal c xs := by
  have key := congrArg (fun ts => (ts.take n).map Prod.fst) form.interface
  change xs.map Datum.ty = parameters c.original.decl c.call.arity
  rw [arity form, kinds]
  simpa [parameters, Vive.Compiler.Correspondence.Conversion.parameter, List.map_take, List.map_map,
    Function.comp_def] using key.symm

theorem formula {schema : Schema n} (form : Verified source c.original schema) (args : Legal c xs)
    (tree : schema.tree.eval (inputs (slots xs)) = val.map Datum.value) :
    Finished source c.original policy m c.call.arity xs val := by
  obtain ⟨ok, out, run, status, result⟩ :=
    Arithmetic.Conversion.program (policy := policy) (extra := 0) (m := m) form.program args.source
  rw [arity form]
  rw [tree] at status result
  cases val with
  | none =>
    cases status
    exact ⟨_, out, run, .refusal⟩
  | some x =>
    cases status
    exact ⟨_, out, run, .value x (result rfl)⟩

end ViveProofs.Exports.Floating
