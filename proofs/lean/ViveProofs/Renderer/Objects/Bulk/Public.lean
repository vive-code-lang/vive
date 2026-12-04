-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Profile
import ViveProofs.Renderer.Objects.Export

namespace ViveProofs.Renderer.Objects.Bulk
open Vive Core Reference
open C.Preprocessor (Settings Defines)
open C.Objects.Machine (Bases)
open C.Objects.Public (Pointer Status release)
open Compiler.Rendered.ObjectExports (prepare invoke_prepared)
open Compiler.Rendered.ObjectCopies (copies)

variable {p : Checked} {l : Native.Lowering} (e : Compiler.Rendered.ObjectProfiles.Export p l root symbol action copies)
variable (cfg : Settings) (defs : Defines) (fold : Bool)

def publicAt (args : Slots) (dst : Nat → Pointer) (base : Bases) (m : Memory) (fuel : Nat) (helpers : C.Views.Helpers) :=
  match C.Preprocessor.Projection.source cfg defs e.raw.unit with
  | none => Status.undefined
  | some unit => C.Objects.Public.run unit symbol (prepare args dst) base m.regions fuel helpers (engine (C.Preprocessor.Speed.enabled defs) fold)

theorem dispatch (fuel : Nat) :
    publicAt e cfg defs fold args dst base m fuel h =
      if C.Objects.Public.preflight e.wrapper.header (prepare args dst) base h then
        release e.wrapper.header (prepare args dst) base (execute l root cfg defs fold e.raw.unit base args m fuel)
      else .returned false m.regions := by
  simp [publicAt,C.Objects.Public.run,C.Objects.Public.invoke,e.workers.configured cfg defs,
    e.parses,e.wrapper.invokes,invoke_prepared,execute]

private abbrev Outcomes (h c : Status) :=
  (∀ ok bytes, h = .returned ok bytes ↔ c = .returned ok bytes) ∧ (h = .undefined ↔ c = .undefined)

private theorem outcomes (pair : Together e.workers.baseline.link.image.proc.decl.args.length x y) :
    Outcomes (release e.wrapper.header args base x) (release e.wrapper.header args base y) := by
  cases pair with
  | pending => simp [Outcomes,C.Objects.Public.release]
  | @returned s t _ _ eq =>
    have same : ∀ d ∈ C.Objects.Public.destinations e.wrapper.header.parameters, s[d.1]?.join = t[d.1]?.join := by
      intro d hd
      have valid := (e.wrapper.results d hd).1
      cases hit : e.workers.baseline.link.image.proc.decl.args[d.1]? with
      | none => simp [hit] at valid
      | some _ => rw [eq _ (List.getElem?_eq_some_iff.mp hit).1]
    rw [C.Objects.Public.release_congr same]
    simp [Outcomes]

private theorem paired (helpers : C.Views.Helpers.Linked h)
    (init : Public.admitted e.base args dst base → Public.Initial e.base args dst base m) :
    let same := fun i j => Outcomes (publicAt e cfg defs fold args dst base m i h) (Public.issued e.base args dst base m j h)
    (∀ i, ∃ j, same i j) ∧ (∀ j, ∃ i, same i j) := by
  dsimp only
  simp only [dispatch,Public.issued,C.Objects.Public.run,e.base.wrapper.parsed,C.Objects.Public.invoke,
    e.base.wrapper.invokes,invoke_prepared]
  by_cases admitted : C.Objects.Public.preflight e.wrapper.header (prepare args dst) base h
  · have pass : C.Objects.Public.preflight e.base.wrapper.header (prepare args dst) base h := admitted
    simp only [admitted,pass,↓reduceIte]
    obtain ⟨_,_,fwd,bwd⟩ := prefixes e.workers cfg defs fold (init ((Public.preflight_iff e.base helpers).mp pass)).values
    constructor
    · intro i
      obtain ⟨j,_,pair⟩ := fwd i
      exact ⟨j,outcomes e pair⟩
    · intro j
      obtain ⟨i,pair⟩ := bwd j
      exact ⟨i,outcomes e pair⟩
  · have fail : ¬ C.Objects.Public.preflight e.base.wrapper.header (prepare args dst) base h := admitted
    simp [admitted,fail,Outcomes]

theorem publicDefined (helpers : C.Views.Helpers.Linked h)
    (init : Public.admitted e.base args dst base → Public.Initial e.base args dst base m) (fuel : Nat) :
    publicAt e cfg defs fold args dst base m fuel h ≠ .undefined := by
  obtain ⟨j,_,same⟩ := (paired e cfg defs fold helpers init).1 fuel
  exact fun bad => Public.defined helpers init j (same.mp bad)

theorem publicReturns (helpers : C.Views.Helpers.Linked h)
    (init : Public.admitted e.base args dst base → Public.Initial e.base args dst base m) (policy : RunPolicy) :
    (∃ fuel, publicAt e cfg defs fold args dst base m fuel h = .returned flag bytes) ↔ Public.Answer e.base args dst base policy m flag bytes := by
  rw [← Public.returns helpers init policy]
  obtain ⟨fwd,bwd⟩ := paired e cfg defs fold helpers init
  constructor
  · rintro ⟨fuel,done⟩
    obtain ⟨j,same,_⟩ := fwd fuel
    exact ⟨j,(same flag bytes).mp done⟩
  · rintro ⟨fuel,done⟩
    obtain ⟨i,same,_⟩ := bwd fuel
    exact ⟨i,(same flag bytes).mpr done⟩

end ViveProofs.Renderer.Objects.Bulk
