-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Prefix

/-!
A foreign worker may implement its contract using a different host state.
The relation between those states only has to be maintained at dispatch.
A refusal in window preflight never enters the worker. The visible reply
includes the ordinary outcome, the output slots and the entire Vive memory.
-/

namespace ViveProofs.Providers
open Vive.Core.Reference Provider

variable {σ τ υ : Type} {impl : Oracle σ} {model : Oracle τ} {related : σ → τ → Prop}

/-- Each concrete reply is permitted by the contract at the related state,
    and the resulting hosts can be used for the next call. -/
def Implements (impl : Oracle σ) (model : Oracle τ) (related : σ → τ → Prop) : Prop :=
  ∀ {s t leaf args mem reply s'}, related s t → impl leaf args mem s reply s' →
    ∃ t', model leaf args mem t reply t' ∧ related s' t'

namespace Implements

theorem refl (model : Oracle σ) : Implements model model Eq := by
  intro s t _ _ _ _ s' eq reply
  subst t
  exact ⟨s', reply, rfl⟩

/-- An adapter may hide its intermediate representation. -/
theorem trans (first : Implements impl model related)
    {spec : Oracle υ} {rel : τ → υ → Prop} (second : Implements model spec rel) :
    Implements impl spec (fun s u => ∃ t, related s t ∧ rel t u) := by
  rintro s u _ _ _ _ s' ⟨t, st, tu⟩ reply
  obtain ⟨t', response, st'⟩ := first st reply
  obtain ⟨u', permitted, tu'⟩ := second tu response
  exact ⟨u', permitted, t', st', tu'⟩

theorem step (sim : Implements impl model related) (states : related s t)
    (ran : Provider.Step p policy impl f stack m s next s') :
    ∃ t', Provider.Step p policy model f stack m t next t' ∧ related s' t' := by
  cases ran with
  | ordinary h => exact ⟨t, .ordinary h, states⟩
  | foreign call =>
    cases call with
    | dispatch site prepared resolved native observed =>
      obtain ⟨t', reply, next⟩ := sim states observed
      exact ⟨t', .foreign (.dispatch site prepared resolved native reply), next⟩

/-- Includes prefixes ending inside a recursive call or just before a
    worker blocks. The active frame and parked callers are identical. -/
theorem history (sim : Implements impl model related) (states : related s t)
    (ran : Provider.Prefix p policy impl root args m s f stack n s') :
    ∃ t', Provider.Prefix p policy model root args m t f stack n t' ∧ related s' t' := by
  induction ran with
  | begin => exact ⟨t, .begin, states⟩
  | next _ action ih =>
    obtain ⟨_, prior, before⟩ := ih
    obtain ⟨_, reply, after⟩ := sim.step before action
    exact ⟨_, .next prior reply, after⟩

/-- Any completed concrete execution, including a synchronous fault and
    its unwind, has an execution permitted by the contract. -/
theorem execution (sim : Implements impl model related) (states : related s t)
    (ran : Provider.Execution p policy impl f stack m s result n s') :
    ∃ t', Provider.Execution p policy model f stack m t result n t' ∧ related s' t' := by
  induction ran generalizing t with
  | stop last =>
    obtain ⟨_, permitted, after⟩ := sim.step states last
    exact ⟨_, .stop permitted, after⟩
  | next action _ ih =>
    obtain ⟨_, permitted, mid⟩ := sim.step states action
    obtain ⟨_, suffix, after⟩ := ih mid
    exact ⟨_, .next permitted suffix, after⟩

end Implements
end ViveProofs.Providers
