-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Generation

/-! The conversion operands of the source judgments
    form exactly the images of the raw solver models.
    Selecting defaults filters the same possibilities
    on both sides, preserving the ordered demands. -/
namespace ViveProofs.Inference.Bodies.Conversions
open Vive.Surface Vive.Surface.Elaboration Unification

open Elaboration.Defaults (WithHints)

def possible (input : γ → Prop) (spec : Policy γ β) (hs : Hints) := ∃ g v ds, input g ∧ spec g (v,hs) ds

def resolved (input : γ → Prop) (spec : Policy γ β) : Rule γ β :=
  fun g v ds => ∃ hs, spec g (v,hs) ds ∧ Selects (possible input spec) hs

def models (q : Problem) := WithHints (Model q.store) q.defaults

variable {r : Reading α β} {ctx : Assignment → γ} (h : Issued r q ctx spec x z cs hs phase)
include h

theorem Issued.alternatives : possible (Inference.Alternatives q ctx) spec = Alternatives (Model z.store) hs := by
  funext opts
  apply propext
  constructor
  · rintro ⟨_,_,_,⟨σ,m,rfl⟩,s⟩
    obtain ⟨τ,n,_,_,eq,_⟩ := h.complete m s
    exact ⟨τ,n,eq⟩
  · rintro ⟨σ,m,rfl⟩
    exact ⟨_,_,_,⟨σ,h.move.models m,rfl⟩,h.sound m⟩

variable (empty_ : q.defaults = #[])
include empty_

theorem Issued.selected : models z σ ↔ Model z.store σ ∧ Selects (possible (Inference.Alternatives q ctx) spec) (hints hs σ) := by
  rw [h.alternatives,selects_iff]
  exact h.records.interprets empty_

theorem Issued.chosen (m : models z σ) : resolved (Inference.Alternatives q ctx) spec (ctx σ) (r.value x σ) (demands σ cs) := by
  obtain ⟨m,a⟩ := (h.selected empty_).mp m
  exact ⟨_,h.sound m,a⟩

theorem Issued.extends_ (m : Model q.store σ) (s : resolved (Inference.Alternatives q ctx) spec (ctx σ) t ds) :
    ∃ τ, models z τ ∧ AgreesOn q.store.size σ τ ∧ r.value x τ = t ∧ demands τ cs = ds := by
  obtain ⟨opts,src,sel⟩ := s
  obtain ⟨τ,n,same,eq,hint_,d⟩ := h.complete m src
  exact ⟨τ,(h.selected empty_).mpr ⟨n,hint_.symm ▸ sel⟩,same,eq,d⟩

theorem Issued.principal : IsPrincipal (Inference.Alternatives q ctx) (resolved (Inference.Alternatives q ctx) spec) ty ds ↔
    (∃ σ, models z σ) ∧ ∀ σ, models z σ → r.value x σ = ty ∧ demands σ cs = ds := by
  constructor
  · rintro ⟨⟨_,⟨σ,m,rfl⟩,src⟩,fixed⟩
    obtain ⟨τ,m,_⟩ := h.extends_ empty_ m src
    exact ⟨⟨τ,m⟩,fun v n => fixed _ _ _ ⟨_,h.move.models n.1,rfl⟩ (h.chosen empty_ n)⟩
  · rintro ⟨⟨τ,m⟩,k⟩
    obtain ⟨rfl,rfl⟩ := k τ m
    refine ⟨⟨_,⟨_,h.move.models m.1,rfl⟩,h.chosen empty_ m⟩,?_⟩
    rintro _ t us ⟨σ,n,rfl⟩ src
    obtain ⟨v,s,_,rfl,rfl⟩ := h.extends_ empty_ n src
    exact k v s

end ViveProofs.Inference.Bodies.Conversions
