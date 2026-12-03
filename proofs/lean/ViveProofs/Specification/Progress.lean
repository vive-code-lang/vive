-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Providers
import ViveProofs.Specification.Total

/-! A provider implementation may select fewer replies than its model.
    To transfer total correctness it must preserve the existence of a
    reply at each enabled dispatch. Each chosen reply may then be matched
    independently, using the relation on private host states. -/
namespace ViveProofs
open Vive.Core Reference Vive.Compiler.Correspondence

variable {σ τ υ : Type} {impl : Provider.Oracle σ} {model : Provider.Oracle τ}
  {related : σ → τ → Prop}

namespace Providers

/-- At related hosts, an abstract reply for a given leaf, argument frame
    and memory implies the existence of a concrete reply for that call. -/
def PreservesAvailability (impl : Provider.Oracle σ) (model : Provider.Oracle τ)
    (related : σ → τ → Prop) : Prop :=
  ∀ {s t leaf args m}, related s t → (∃ out t', model leaf args m t out t') →
    ∃ out s', impl leaf args m s out s'

theorem PreservesAvailability.refl (oracle : Provider.Oracle σ) :
    PreservesAvailability oracle oracle Eq := by
  rintro s t _ _ _ rfl reply
  exact reply

theorem PreservesAvailability.trans (first : PreservesAvailability impl model related)
    {spec : Provider.Oracle υ} {rel : τ → υ → Prop} (second : PreservesAvailability model spec rel) :
    PreservesAvailability impl spec (fun s u => ∃ t, related s t ∧ rel t u) := by
  rintro s u _ _ _ ⟨t, st, tu⟩ reply
  exact first st (second tu reply)

theorem PreservesAvailability.enabled (avail : PreservesAvailability impl model related)
    (hosts : related s t) (step : ∃ next t', Provider.Step p policy model f ks m t next t') :
    ∃ next s', Provider.Step p policy impl f ks m s next s' := by
  obtain ⟨_, _, ran⟩ := step
  cases ran with
  | ordinary h => exact ⟨_, s, .ordinary h⟩
  | foreign call =>
    cases call with
    | dispatch site prepared resolved native observed =>
      obtain ⟨_, _, reply⟩ := avail hosts ⟨_, _, observed⟩
      exact ⟨_, _, .foreign (.dispatch site prepared resolved native reply)⟩

end Providers

namespace Specification

variable {abstractPost : Postcondition τ} {concretePost : Postcondition σ}

/-- The model supplies progress. Simulation justifies every choice the
    implementation makes, including every resumed caller and final exit. -/
theorem Total.refine (valid : Total graph policy model abstractPost f ks m t)
    (sim : Providers.Implements impl model related)
    (avail : Providers.PreservesAvailability impl model related)
    (transfer : ∀ out n s t, related s t → abstractPost out n t → concretePost out n s)
    (hosts : related s t) :
    Total graph policy impl concretePost f ks m s := by
  induction valid generalizing s with
  | live enabled done more ih =>
    refine .live (avail.enabled hosts enabled) ?_ ?_
    · intro out n h last
      obtain ⟨_, match_, states⟩ := sim.step hosts last
      exact transfer _ _ _ _ states (done _ _ _ match_)
    · intro g ls n h step
      obtain ⟨_, match_, states⟩ := sim.step hosts step
      exact ih _ _ _ _ match_ states

/-- Transfer total correctness from the expanded source and its abstract
    provider to the linked Reference graph with its concrete provider.
    Availability concerns transitions in the modeled machine. -/
theorem total_refinement {v : Selection.Validation src linked graph named root}
    (translation : Whole.Certificate catalog v)
    (valid : Correct translation.meaning root policy model args m t abstractPost)
    (sim : Providers.Implements impl model related)
    (avail : Providers.PreservesAvailability impl model related) (hosts : related s t)
    (transfer : ∀ out n s t, related s t → abstractPost out n t → concretePost out n s) :
    Correct graph root policy impl args m s concretePost := by
  obtain ⟨proc, found, proof⟩ := (total_iff translation).mp valid
  exact ⟨proc, found, proof.refine sim avail transfer hosts⟩

end Specification
end ViveProofs
