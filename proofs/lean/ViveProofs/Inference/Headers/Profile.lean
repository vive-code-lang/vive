-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Support

/-! One compatible source derivation with unambiguous call heads
    supplies both the worklist's shape and its initial model. Legal
    assignments are expressed by declaration name and position. -/

namespace ViveProofs.Inference.Headers

open Vive.Surface Vive.Surface.Elaboration
open Unification

/-- The finite statement grammar and its source equations admit a
    joint assignment. Calls in these bodies select a declared head
    for every incoming type. -/
def Recognized (s : Schema) (ds : Array Decl) :=
  ∃ ρ, Respects s.plans ρ ∧
    let rows := assignment s.plans ρ
    ∀ d ∈ ds, BodyWith s (clear s.language (Applies s rows)) rows d

def Tagged (q : Problem) := q.tags = initialTags q.env

theorem prepared_tags (ok : prepare work env ext templates = .ok checker) : Tagged checker.problem := by
  have law := prepared ok
  have tag := congrArg Problem.tags law.same
  have env_ : checker.problem.env = env := law.env
  unfold Tagged
  rw [env_]
  exact tag

private theorem unambiguous_eq (h : Tagged q) (name : Token) :
    Discovery.Unambiguous (schema q).language name = Discovery.Unambiguous (preparedLanguage q) name := by
  have tags : (preparedLanguage q).tags = (schema q).language.tags := h
  exact propext ⟨fun x => ⟨by rw [tags]; exact x.immediate, x.distinct⟩,
    fun x => ⟨by rw [← tags]; exact x.immediate, x.distinct⟩⟩

private theorem clear_eq (tag : Tagged q) (σ : Assignment) :
    clear (schema q).language (Applies (schema q) (values q σ)) =
      clear (preparedLanguage q) (Discovery.Contract (preparedLanguage q) σ) := by
  rw [contract_eq]
  funext name args result
  simp only [clear, unambiguous_eq tag]

theorem Recognized.profile (h : Recognized (schema q) ds) (cat : Catalog q) (tag : Tagged q) :
    Discovery.Profile q ds ∧ ∃ σ, Discovery.Satisfies q ds σ := by
  obtain ⟨ρ, rs, bodies⟩ := h
  obtain ⟨σ, model, map⟩ := cat.realize rs
  have rows : values q σ = assignment (schema q).plans ρ := map.values
  rw [← rows] at bodies
  have each (d : Decl) (mem : d ∈ ds) (body sig) (part : Discovery.participant (preparedLanguage q) d = some (body, sig)) :
      (∃ last, Discovery.Script (preparedLanguage q) (Discovery.paramKeys sig) body.toList last) ∧
      ∃ names, Discovery.Block (preparedLanguage q) (Discovery.Contract (preparedLanguage q) σ)
        (σ sig.result) (Discovery.formals sig σ) body.toList names := by
    obtain ⟨src, found⟩ := (participant_iff ..).mp part
    obtain ⟨names, block⟩ := bodies d mem _ (read σ sig) src (by simp [values, found])
    rw [clear_eq tag, read_lexical] at block
    have checked := block_support (block_env (k := preparedLanguage q) block rfl)
    obtain ⟨last, syntax_, _⟩ := checked.2 _ (initial_names sig σ)
    exact ⟨⟨last, syntax_⟩, names, checked.1⟩
  exact ⟨⟨cat.headers, fun d mem body sig hit => (each d mem body sig hit).1⟩,
    σ, model, fun d mem body sig hit => (each d mem body sig hit).2⟩

theorem Recognized.observed (h : Recognized (schema q) ds) (cat : Catalog q) (tag : Tagged q)
    (ref : reference q a = some i) :
    Discovery.reported (PrivateInputs.discover q ds) i = some t ↔ Determines (schema q) ds a t := by
  obtain ⟨shape, compatible⟩ := h.profile cat tag
  exact (Discovery.inferred_iff shape cat.frame.valid.bounded compatible (cat.slot_bound ref) t).trans
    (determines_iff cat ref).symm

end ViveProofs.Inference.Headers
