-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Mathematics

/-!
# Public numerical outcomes on the original selected graph

On the reference platform, a completed C call and a completed
original Core return entail one another, with the specified value
of the result pointer and the entire caller store. The budgets
can differ across optimization. The same exact result holds under
any host if the worker has only uniquely determined primitives.

For a direct translation, `permitted_result` also accounts for
the host's choice of quiet NaN payload at each arithmetic step.
For optimized workers the public result uses the optimizer's
deterministic preservation theorem when the inspected primitives
have unique results. The reference-platform theorem covers both
paths and every validated worker.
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

def Published (caller : Store) (dst : Nat) (value : Option Datum) (ok : Bool) (store : Store) :=
  ok = value.isSome ∧ store = publish caller dst value

def Corresponds (c : Artifact source name product) (policy : RunPolicy) (mem : Memory)
    (ctrl : Bool) (host : Platform) (xs : List Datum) (dst : Nat) (caller : Store) :=
  ∀ status out, (∃ fuel, run c.call ctrl host xs dst caller fuel = .returned status out) ↔
    ∃ v, Published caller dst v status out ∧ Finished source c.original policy mem c.call.arity xs v

theorem corresponds (h : Legal c xs) (admit : Admitted c.call ctrl) (ready : Ready c.call dst caller)
    (pair : ∀ k, Paired c.call.image policy mem host Prediction.reference (slots xs) k) :
    Corresponds c policy mem ctrl host xs dst caller := by
  intro ok out
  constructor
  · rintro ⟨k, ret⟩
    obtain ⟨v, success, stored, ran⟩ := (exact_iff admit ready h.target (pair k)).mp ret
    exact ⟨v, ⟨success, stored⟩, (finished_iff h).mpr ⟨k, ran⟩⟩
  · rintro ⟨v, ⟨status, final⟩, source⟩
    obtain ⟨k, ran⟩ := (finished_iff h).mp source
    exact ⟨k, (exact_iff admit ready h.target (pair k)).mpr ⟨v, status, final, ran⟩⟩

theorem reference_iff (h : Legal c xs) (admit : Admitted c.call ctrl) (ready : Ready c.call dst caller) :
    Corresponds c policy mem ctrl canonical xs dst caller :=
  corresponds h admit ready (issued_reference c.call.image (supplied c.call.signature h.target))

theorem unique_iff (h : Legal c xs) (admit : Admitted c.call ctrl) (ready : Ready c.call dst caller)
    (one : c.call.image.singleResult) (target : Renderer.Floating.Group.Requires c.call.image platform) :
    Corresponds c policy mem ctrl platform xs dst caller :=
  corresponds h admit ready (issued_unique c.call.image one (supplied c.call.signature h.target) target)

theorem Finished.permitted (h : Finished p q policy m arity xs v) : Permitted p q policy m arity xs v := by
  obtain ⟨_, out, ran, held⟩ := h
  exact ⟨out, Completion.of_reference (Provider.Execution.of_exec ran), held⟩

private theorem direct (path : Path p root t) (left : p.findProc? root = some a) (right : t.findProc? root = some b)
    (same : path.isDirect) (ran : Permitted t b policy m arity xs v) : Permitted p a policy m arity xs v := by
  cases path with
  | direct => cases Option.some.inj (left.symm.trans right); exact ran
  | optimized _ => contradiction

theorem permitted_result (h : Legal c xs) (admit : Admitted c.call ctrl) (ready : Ready c.call dst caller)
    (stable : c.stable) (target : Renderer.Floating.Group.Requires c.call.image platform)
    (ran : run c.call ctrl platform xs dst caller fuel = .returned status store) :
    ∃ v, Published caller dst v status store ∧ Permitted source c.original policy mem c.call.arity xs v := by
  obtain ⟨v, ok, pub, out⟩ := allowed (policy := policy) (mem := mem) admit ready h.target target ran
  rcases Bool.or_eq_true_iff.mp stable with simple|common
  · rcases Bool.or_eq_true_iff.mp simple with same|one
    · exact ⟨v, ⟨ok, pub⟩, direct c.path c.found c.call.image.selected same out⟩
    · obtain ⟨v, pub, out⟩ := (unique_iff (policy := policy) (mem := mem) h admit ready one target _ _).mp ⟨fuel, ran⟩
      exact ⟨v, pub, out.permitted⟩
  · obtain ⟨form, _⟩ := Option.isSome_iff_exists.mp common
    exact ⟨v, ⟨ok,pub⟩, (optimized_iff form h).mpr out⟩

theorem forward_result (h : Legal c xs) (admit : Admitted c.call ctrl) (ready : Ready c.call dst caller)
    (stable : c.stable) (target : Renderer.Floating.Group.Requires c.call.image platform) (forward : c.call.image.Forward)
    (enough : c.call.image.budget ≤ fuel) :
    ∃ v, run c.call ctrl platform xs dst caller fuel = reports caller dst v ∧
      Permitted source c.original policy mem c.call.arity xs v := by
  obtain ⟨_, done, _⟩ := terminates (policy := policy) (mem := mem) admit ready h.target target forward enough
  obtain ⟨v, ⟨ok, bits⟩, allowed⟩ := permitted_result (policy := policy) (mem := mem) h admit ready stable target done
  refine ⟨v, ?_, allowed⟩
  rw [done, reports, ok, bits]
  rfl

/-- A wrapper without the admission helper uses only bit transport
    and word operations. Its result has no numerical host premise. -/
theorem unguarded_iff (h : Legal c xs) (raw : c.call.adapter.strict = false) (ready : Ready c.call dst caller) :
    Corresponds c policy mem ctrl platform xs dst caller := by
  have free : c.call.image.primitives = [] := by
    rcases c.call.guarded with guard_|empty
    · rw [raw] at guard_
      contradiction
    · simpa using empty
  exact corresponds h (by simp [Admitted, Vive.C.Floating.Adapter.permits, raw]) ready
    (Renderer.Floating.Group.issued_bits c.call.image free (supplied c.call.signature h.target))

end ViveProofs.Exports.Floating
