-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Family
import ViveProofs.Inference.Bodies.Conversions.DiscoveryRules.Ordinary

/-! The worklist starts with declared properties only.
    Reading its signature cells as source positions yields
    precisely the lexical environments of the written
    signature family, including imported contracts. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (context)
open Headers (specification preparedLanguage)

abbrev lexical (s : Headers.Schema) := Conversions.DiscoveryRules.ordinary (Checking.Allowed s)

theorem same_body (w : World) : BodiesOf (lexical s) s work w ↔ ∀ a ∈ work, ∃ ds, Group.Procedure s.env none a w ds := by
  unfold BodiesOf
  constructor
  · intro h a m
    obtain ⟨hs,ds,body⟩ := h a m
    exact ⟨ds,Conversions.DiscoveryRules.procedure.mp ⟨hs,body⟩⟩
  · intro h a m
    obtain ⟨ds,body⟩ := h a m
    obtain ⟨hs,value⟩ := Conversions.DiscoveryRules.procedure.mpr body
    exact ⟨hs,ds,value⟩

theorem family_iff : Family (lexical s) s work w ↔ Declarations.Typing s work w := by
  rw [Family,same_body]
  simp only [Declarations.Typing,Output.Typing,Group.Whole,Array.mem_toList]

theorem needs : Needs (lexical s) s work = Declarations.Required s work := by
  funext a t
  simp only [Needs,family_iff,Declarations.required]

theorem compatible_iff : (∃ w, Family (lexical s) s work w) ↔ Declarations.Compatible s work := by
  simp [family_iff,Declarations.compatible_iff]

variable {work : Array Work} {env : TypeEnv} {ts : Headers.Templates} {checker : BodyChecker}
variable (prep : prepare work env ext ts = .ok checker) (form : Checking.Plain (specification work env ts) work r)
include prep

theorem input : Input (lexical (specification work env ts)) (PrivateInputs.context checker.problem) :=
  input_from prep (fun _ m => Checking.selected prep m)

include form in
theorem catalog : Catalog (lexical (specification work env ts)) (preparedLanguage checker.problem) work :=
  catalog_from prep form.1.distinct form.2 (fun _ hit => form.1.grammar hit)

include form in
theorem covers : Covers (lexical (specification work env ts)) work checker.problem := ⟨input prep,catalog prep form⟩

theorem reference (rep : Headers.Realizes checker.problem σ ρ) :
    joint (lexical (specification work env ts)) (preparedLanguage checker.problem) work σ ↔
      ∀ w ∈ work, ∃ ds, Declarations.Procedure (specification work env ts) w ρ ds := by
  rw [source prep,same_body,scope prep rep]
  rfl

theorem realizes (h : Declarations.Joint (specification work env ts) work ρ) :
    ∃ σ, Solves (lexical (specification work env ts)) (PrivateInputs.context checker.problem) work σ ∧ Headers.Realizes checker.problem σ ρ := by
  have info := Headers.prepared prep
  obtain ⟨σ,m,rep⟩ := info.catalog.realize (by rw [info.rows]; exact h.1)
  exact ⟨σ,⟨m,(reference prep rep).mpr h.2⟩,rep⟩

theorem solution (m : Solves (lexical (specification work env ts)) (PrivateInputs.context checker.problem) work σ) :
    ∃ ρ, Declarations.Joint (specification work env ts) work ρ ∧ Headers.Realizes checker.problem σ ρ := by
  have rep := Headers.projection checker.problem σ
  have fam := rep.respects (Headers.prepared prep).catalog.frame m.1
  rw [(Headers.prepared prep).rows] at fam
  exact ⟨_,⟨fam,(reference prep rep).mp m.2⟩,rep⟩

theorem required (found : Headers.reference checker.problem a = some i) :
    Required (lexical (specification work env ts)) (PrivateInputs.context checker.problem) work i t ↔
      Declarations.Required (specification work env ts) work a t := by
  rw [needed prep found,needs]

end ViveProofs.Inference.Bodies.Replacements
