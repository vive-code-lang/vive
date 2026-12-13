-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.RenderedFloating.Export
import ViveProofs.Exports.Floating.Returns
import ViveProofs.Renderer.Floating.Flow.Optimized

/-!
# Transporting a numerical observation across the validated optimizer

Equality of public parameter types and occupancy supplies the
same physical arguments on the original and transformed graph.
The optimization certificate relates completed observations with
independent instruction budgets. Projecting the declared result
slot from that observation preserves its status and exact bits.
The direct path is the selected graph itself.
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

abbrev Artifact := Vive.Compiler.RenderedFloating.Export.Artifact
abbrev Legal (c : Artifact source name product) := Accepted c.original.decl c.call.arity

variable {c : Artifact source name product} {xs : List Datum}

theorem same_modes {a b : Proc} (pin : SameParameters a b) : a.args.map Slot.live = b.args.map Slot.live := by
  simpa [key, List.map_map, Function.comp_def] using congrArg (List.map Prod.snd) pin

theorem source_modes (c : Artifact source name product) : Modes c.original.decl c.call.arity :=
  (same_modes c.parameters).trans c.call.signature.modes

theorem same_types {a b : Proc} (same : SameParameters a b) (n : Nat) : parameters a n = parameters b n := by
  have types := congrArg (fun ts => (ts.take n).map Prod.fst) same
  simpa [parameters, key, List.map_take, List.map_map, Function.comp_def] using types

theorem accepted_of {a b : Proc} {n : Nat} (same : SameParameters a b) (h : Accepted a n xs) : Accepted b n xs := by
  change Offered (parameters b n) xs
  rwa [←same_types same n]

theorem source_outside (offered : Payloads (parameters c.original.decl c.call.arity) xs)
    (bad : within (parameters c.original.decl c.call.arity) xs = false) :
    run c.call ctrl platform xs dst caller fuel = .returned false caller := by
  rw [same_types c.parameters] at offered bad
  exact outside offered bad

theorem Legal.target (h : Legal c xs) : Arguments c.call xs :=
  accepted_of c.parameters h

theorem Legal.source (h : Legal c xs) : Inputs source.records c.original.decl (slots xs) :=
  (supplied_modes (source_modes c) h).toInputs

theorem completed_path (path : Path p root t) (left : p.findProc? root = some a) (right : t.findProc? root = some b)
    (supplied : Inputs p.records a.decl args) :
    Completed p a policy args m obs mem ↔ Completed t b policy args m obs mem := by
  cases path with
  | direct => cases Option.some.inj (left.symm.trans right); rfl
  | optimized eq => exact Renderer.Optimization.completed_certificate eq left right supplied

theorem Staged.copy (h : Staged i s ok val) (equal : s[i]! = t[i]!) : Staged i t ok val := by
  cases h with
  | refusal => exact .refusal
  | value x got => exact .value x (equal.symm.trans got)

abbrev Finished (p : Checked) (q : CheckedProc) (policy : RunPolicy) (m : Memory) (arity : Nat)
    (xs : List Datum) (val : Option Datum) := ∃ fuel, Executed p q policy m fuel arity xs val

private theorem project (inside : arity < a.decl.args.length) (width : b.decl.args.length = a.decl.args.length)
    (pass : ∀ r, Completed p a policy (slots xs) mem r mem → Completed t b policy (slots xs) mem r mem)
    (h : Finished p a policy mem arity xs val) : Finished t b policy mem arity xs val := by
  obtain ⟨k, s, run, done⟩ := h
  obtain ⟨j, out, copied, keep⟩ := pass _ ⟨k, _, run, rfl⟩
  cases out with
  | fault _ => cases keep
  | returned ok v =>
    rw [width] at keep
    obtain ⟨rfl, eq⟩ := Renderer.Floating.Flow.Optimized.observation inside keep.symm
    exact ⟨j, v, copied, done.copy eq⟩

theorem finished_iff (h : Legal c xs) :
    Finished source c.original policy mem c.call.arity xs val ↔ Finished c.target c.call.image.proc policy mem c.call.arity xs val := by
  have left := arity_eq (source_modes c)
  have right := arity_eq c.call.signature.modes
  have pass : ∀ r, Completed source c.original policy (slots xs) mem r mem ↔
      Completed c.target c.call.image.proc policy (slots xs) mem r mem :=
    fun _ => completed_path c.path c.found c.call.image.selected h.source
  exact ⟨project (by omega) (by omega) (fun r => (pass r).mp), project (by omega) (by omega) (fun r => (pass r).mpr)⟩

end ViveProofs.Exports.Floating
