-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Collection.Visit

/-! Exact traversal of the declaration source. Each transition
    consumes a nonempty interval. The ordered publications and
    terminal environment characterize every successful collection. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame.Collection (State run)
open Total (Result)

namespace Collection

inductive Walk (path : String) (lines : Array String) (mask : Nat → Prop) : State → List Entry → State → Prop
  | here : Walk path lines mask s [] s
  | next (live : s.pos < lines.size) (step : Visit path lines mask s xs t)
      (rest : Walk path lines mask t ys u) : Walk path lines mask s (xs++ys) u

theorem Walk.forward (h : Walk path lines mask s es t) : s.pos ≤ t.pos := by
  induction h with
  | here => exact Nat.le_refl _
  | next live step _ ih => exact Nat.le_trans (Nat.le_of_lt (step.forward live).1) ih

theorem Walk.within (h : Walk path lines mask s es t) (live : s.pos ≤ lines.size) : t.pos ≤ lines.size := by
  induction h with
  | here => exact live
  | next here step _ ih => exact ih (step.forward here).2

theorem Walk.read (h : Walk path lines mask s es t) (eof : lines.size ≤ t.pos) (ok : Mask hidden mask) :
    run path lines hidden s = .ok t.families := by
  induction h with
  | here => rw [run,if_neg (Nat.not_lt.mpr eof)]; rfl
  | next live step _ ih => rw [run,if_pos live,step.run live ok]; exact ih eof

private theorem traversal (ok : Mask hidden mask) (h : run path lines hidden s = .ok fs) :
    ∃ es t, Walk path lines mask s es t ∧ lines.size ≤ t.pos ∧ t.families = fs := by
  rw [run] at h
  split at h
  next live =>
    obtain ⟨u,one,rest⟩ := Vive.Core.Result.bind_ok h
    obtain ⟨xs,step⟩ := (visit_iff live ok).mp one
    have inc := step.forward live
    obtain ⟨ys,t,trace,end_,eq⟩ := traversal ok rest
    exact ⟨xs++ys,t,.next live step trace,end_,eq⟩
  next done => exact ⟨[],s,.here,by omega,Except.ok.inj h⟩
termination_by lines.size - s.pos

theorem run_iff (ok : Mask hidden mask) (within : s.pos ≤ lines.size) :
    run path lines hidden s = .ok fs ↔ ∃ es t, Walk path lines mask s es t ∧ t.pos = lines.size ∧ t.families = fs := by
  constructor
  · intro read
    obtain ⟨es,t,h,end_,eq⟩ := traversal ok read
    exact ⟨es,t,h,Nat.le_antisymm (h.within within) end_,eq⟩
  · rintro ⟨es,t,h,last,rfl⟩; exact h.read (by omega) ok

theorem checked (s : State) : Result path (run path lines hidden s) := by
  rw [run]
  split
  next live =>
    refine (visit_checked live).bind ?_
    intro t read
    have ok : Mask hidden (fun i => hidden.contains i) := fun _ => Iff.rfl
    obtain ⟨es,v⟩ := (visit_iff live ok).mp read
    have inc := v.forward live
    exact checked t
  next => trivial
termination_by lines.size - s.pos

end Collection

end ViveProofs.Parser.Family
