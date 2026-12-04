-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Fetch
import ViveProofs.Scheduling.Admission.Dynamic.External.Source

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical.SmallStep (dispatch Tick Path Activation)
open Lexical (HostFrame)

namespace Probe
variable {src : Lexical.Borrowed.Program} {poll : Poller σ} {pol : RunPolicy}
  {x z : Store σ} {a : Activation} {req : Lexical.Request}

abbrev complete (src : Lexical.Borrowed.Program) (pol : RunPolicy) (poll : Poller σ) := source src pol (settled poll)
abbrev finite (src : Lexical.Borrowed.Program) (pol : RunPolicy) (poll : Poller σ) (n : Nat) :=
  source src pol (HostFrame.oracle (bounded poll n))

private theorem observes (hit : dispatch (finite src pol poll n) a req ws x c z) :
    dispatch (complete src pol poll) a req ws x c z := by
  cases req <;> try exact hit
  obtain ⟨v,⟨r,b⟩,eq⟩ := hit
  exact ⟨v,⟨response r,b⟩,eq⟩

private theorem receives (hit : dispatch (complete src pol poll) a req ws x c z) :
    ∃ n, ∀ k ≥ n, dispatch (finite src pol poll k) a req ws x c z := by
  cases req <;> try exact ⟨0,fun _ _ => hit⟩
  obtain ⟨v,⟨r,b⟩,eq⟩ := hit
  obtain ⟨n,seen⟩ := ample r
  exact ⟨n,fun k le => ⟨v,⟨seen k le,b⟩,eq⟩⟩

private theorem observed (hit : Tick (dispatch (finite src pol poll n)) c x q z) :
    Tick (dispatch (complete src pol poll)) c x q z := by
  induction hit with
  | request h => exact .request (observes h)
  | enter _ ih => exact .enter ih
  | resume => exact .resume
  | loop => exact .loop

private theorem received (hit : Tick (dispatch (complete src pol poll)) c x q z) :
    ∃ n, ∀ k ≥ n, Tick (dispatch (finite src pol poll k)) c x q z := by
  induction hit with
  | request h =>
    obtain ⟨n,enough⟩ := receives h
    exact ⟨n,fun k le => .request (enough k le)⟩
  | enter _ ih =>
    obtain ⟨n,enough⟩ := ih
    exact ⟨n,fun k le => .enter (enough k le)⟩
  | resume => exact ⟨0,fun _ _ => .resume⟩
  | loop => exact ⟨0,fun _ _ => .loop⟩

theorem bounded (h : Path (dispatch (complete src pol poll)) c x q z) :
    ∃ n, ∀ k ≥ n, Path (dispatch (finite src pol poll k)) c x q z := by
  induction h with
  | refl => exact ⟨0,fun _ _ => .refl⟩
  | cons step _ ih =>
    obtain ⟨i,first_⟩ := received step
    obtain ⟨j,rest⟩ := ih
    exact ⟨max i j,fun k h => .cons (first_ k (by omega)) (rest k (by omega))⟩

theorem sound (h : Path (dispatch (finite src pol poll n)) c x q z) :
    Path (dispatch (complete src pol poll)) c x q z := by
  induction h with
  | refl => exact .refl
  | cons step _ ih => exact .cons (observed step) ih

end Probe

end ViveProofs.Scheduling.Admission.Dynamic.External
