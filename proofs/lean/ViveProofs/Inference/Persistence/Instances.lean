-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Persistence.Across
import ViveProofs.Effects.Generation.Expansion

/-! A successful instance request either reuses its existing name or
    allocates and checks a body under a generated name. Every stage
    retains the solver equations and authored signature slots. -/

namespace ViveProofs.Inference.Persistence

open Vive.Surface Vive.Surface.Elaboration
open Unification

open ViveProofs.Parser (Reads reads_bind Steps)
open ViveProofs.Effects.Generation (made_function lifted step_iff)

structure Advance (q z : Problem) (a b : Instances) : Prop where
  across : Across q z
  built : Bodies q a.rows.toList → Bodies z b.rows.toList

theorem Advance.refl (q : Problem) (a : Instances) : Advance q q a a := ⟨.refl _, id⟩
theorem Advance.then (h : Advance q z a b) (k : Advance z u b c) : Advance q u a c :=
  ⟨h.across.then k.across, k.built ∘ h.built⟩

theorem Advance.before (h : Across q z) (k : Advance z u a b) : Advance q u a b :=
  ⟨h.then k.across, fun built => k.built (built.grow h)⟩

theorem resolve (ok : Reads (Instances.resolve units ts start req) q plan z) : Advance q z start plan := by
  unfold Instances.resolve at ok
  obtain ⟨_, _, path, ok⟩ := (reads_bind ..).mp ok
  apply Advance.before (Preserving.success (by retains_types) path).across
  obtain ⟨arg, _, value, ok⟩ := (reads_bind ..).mp ok
  apply Advance.before ((instanceArgument_keeps req).success value).across
  cases cached : start.names[(req.template.text, arg)]? <;> simp only [cached, pure_bind] at ok
  case some name =>
    cases ok
    exact ⟨.refl _, id⟩
  case none =>
    obtain ⟨d, _, make, ok⟩ := (reads_bind ..).mp ok
    apply Advance.before (Preserving.success (by retains_types) make).across
    obtain ⟨f, shape⟩ := made_function (lifted make)
    simp only [shape, pure_bind] at ok
    obtain ⟨sig, prepared, header, ok⟩ := (reads_bind ..).mp ok
    apply Advance.before ((formals_keeps _).success header).across
    obtain ⟨_, installed, add, ok⟩ := (reads_bind ..).mp ok
    have grown : Across prepared installed := by
      cases add
      exact Across.add prepared sig req.template.text start.names.size
    apply Advance.before grown
    obtain ⟨row, _, body, ok⟩ := (reads_bind ..).mp ok
    have made := infer_built body shape
    have earlier := ((infer_keeps _).success body).across
    obtain ⟨_, _, solved, ok⟩ := (reads_bind ..).mp ok
    have later := (solve_keeps.success solved).across
    cases ok
    refine ⟨earlier.then later, ?_⟩
    intro before r mem orig
    change r ∈ (start.rows.push row).toList at mem
    rcases Array.mem_push.mp (Array.mem_toList.mp mem) with prior | rfl
    · exact before.grow (earlier.then later) _ (Array.mem_toList.mpr prior) orig
    · exact made.grow later orig

private theorem advance (steps : Steps (fun plan => Reads (Instances.step units ts plan)) a q b z) :
    Advance q z a b := by
  induction steps with
  | done read =>
    obtain ⟨_, rfl, rfl⟩ := (step_iff ..).mp read
    exact .refl ..
  | more first _ ih =>
    obtain ⟨_, req⟩ := (step_iff ..).mp first
    exact (resolve req).then ih

theorem expanded (read : Reads (Pass.Recursion.loop (Instances.step units ts) a) q b z) :
    Advance q z a b := advance ((ViveProofs.Parser.loop_iff _).mp read)

@[infer_steps] theorem emit_keeps (plan : Instances) (ts row) : Preserving (plan.emit ts row) := by
  unfold Instances.emit
  retains_types

end ViveProofs.Inference.Persistence
