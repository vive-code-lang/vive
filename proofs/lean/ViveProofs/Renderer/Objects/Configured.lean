-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Export
import ViveProofs.Renderer.Objects.Profile

namespace ViveProofs.Renderer.Objects
namespace Profile
open Vive Core Reference Native.ObjectC.Machine
open Compiler.Rendered.ObjectProfiles (Workers Export)
open C.Preprocessor (Settings Defines)
open C.Objects.Machine (Bases)
open Optimization (Completed)

open C.Objects.Public (Pointer Status release)
open Compiler.Rendered.ObjectExports (prepare invoke_prepared)
variable {p : Checked} {l : Native.Lowering} (e : Compiler.Rendered.ObjectProfiles.Export p l root symbol action)
variable (cfg : Settings) (defs : Defines)

abbrev publicAt (args : Slots) (dst : Nat → Pointer) (base : Bases) (m : Memory) (fuel : Nat) (helpers : C.Views.Helpers) :=
  C.Objects.Motion.publicAt cfg defs e.raw.unit symbol (prepare args dst) base m.regions fuel helpers

theorem dispatch (fuel : Nat) :
    publicAt e cfg defs args dst base m fuel h =
      if C.Objects.Public.preflight e.wrapper.header (prepare args dst) base h then
        release e.wrapper.header (prepare args dst) base (execute l root cfg defs e.raw.unit base args m fuel)
      else .returned false m.regions := by
  simp [publicAt,C.Objects.Motion.publicAt,C.Objects.Public.run,C.Objects.Public.invoke,e.workers.configured cfg defs,
    e.parses,e.wrapper.invokes,invoke_prepared,execute,C.Objects.Motion.workerAt]

private abbrev Outcomes (h c : Status) :=
  (∀ ok bytes, h = .returned ok bytes ↔ c = .returned ok bytes) ∧ (h = .undefined ↔ c = .undefined)

private theorem outcomes (ready : Motion.Together x y) : Outcomes (release w s base x.visible) (release w s base y.visible) := by
  cases ready <;> simp [Outcomes,C.Objects.Public.release,C.Objects.Group.Next.visible]

private theorem agreesAt (same : Motion.Together (selected e.workers defs i base args m) (usual e.workers j base args m)) :
    Outcomes (publicAt e cfg defs args dst base m i h) (Public.issued e.base args dst base m j h) := by
  rw [dispatch e cfg,configured e.workers]
  simp only [Public.issued,C.Objects.Public.run,e.base.wrapper.parsed,C.Objects.Public.invoke,e.base.wrapper.invokes,invoke_prepared]
  change Outcomes (if C.Objects.Public.preflight e.wrapper.header (prepare args dst) base h then _ else _)
    (if C.Objects.Public.preflight e.wrapper.header (prepare args dst) base h then _ else _)
  split
  · exact outcomes same
  · simp [Outcomes]

private theorem slower (fuel : Nat) :
    ∃ j, Outcomes (publicAt e cfg defs args dst base m fuel h) (Public.issued e.base args dst base m j h) := by
  obtain ⟨j,_,_,same⟩ := Motion.forward (sym := l.toModule.symbol root) (s := arguments args) (base := base) (m := m.regions)
    (e.workers.linked (C.Preprocessor.Speed.enabled defs)) fuel
  exact ⟨j,agreesAt e cfg defs same⟩

private theorem faster (fuel : Nat) :
    ∃ i, Outcomes (publicAt e cfg defs args dst base m i h) (Public.issued e.base args dst base m fuel h) := by
  obtain ⟨i,_,_,same⟩ := Motion.backward (sym := l.toModule.symbol root) (s := arguments args) (base := base) (m := m.regions)
    (e.workers.linked (C.Preprocessor.Speed.enabled defs)) fuel
  exact ⟨i,agreesAt e cfg defs same⟩

theorem publicDefined (helpers : C.Views.Helpers.Linked h)
    (init : Public.admitted e.base args dst base → Public.Initial e.base args dst base m) (fuel : Nat) :
    publicAt e cfg defs args dst base m fuel h ≠ .undefined := by
  obtain ⟨j,_,same⟩ := slower (args := args) (dst := dst) (base := base) (m := m) (h := h) e cfg defs fuel
  exact fun bad => Public.defined helpers init j (same.mp bad)

/-- Every profile publishes the source's results at the specified
    pointers on success and retains its complete byte effects on a
    refusal. The call here selects the directives of the raw export. -/
theorem publicReturns (helpers : C.Views.Helpers.Linked h)
    (init : Public.admitted e.base args dst base → Public.Initial e.base args dst base m) (policy : RunPolicy) :
    (∃ fuel, publicAt e cfg defs args dst base m fuel h = .returned flag bytes) ↔ Public.Answer e.base args dst base policy m flag bytes := by
  rw [← Public.returns helpers init policy]
  constructor
  · rintro ⟨fuel,done⟩
    obtain ⟨j,same,_⟩ := slower (args := args) (dst := dst) (base := base) (m := m) (h := h) e cfg defs fuel
    exact ⟨j,(same flag bytes).mp done⟩
  · rintro ⟨fuel,done⟩
    obtain ⟨j,same,_⟩ := faster (args := args) (dst := dst) (base := base) (m := m) (h := h) e cfg defs fuel
    exact ⟨j,(same flag bytes).mpr done⟩

end Profile

end ViveProofs.Renderer.Objects
