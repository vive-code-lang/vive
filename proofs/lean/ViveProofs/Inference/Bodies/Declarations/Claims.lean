-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Declarations.Derivation
import ViveProofs.Inference.Bodies.Output.Table

/-! Private discovery retains each written type and installs
    the eligible omitted positions fixed by all joint source
    typings. The entering assignments respect written types. -/
namespace ViveProofs.Inference.Bodies.Declarations
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (declarations specification)
open Setup (Declared)

def Typing (s : Headers.Schema) (work : Array Work) := Output.Typing s work (Declared s)
def Required (s : Headers.Schema) (work : Array Work) := Setup.Required s work (Declared s)
def Admissible (s : Headers.Schema) (work : Array Work) := Setup.Admissible s work (Declared s)
def Proposal (s : Headers.Schema) (work : Array Work) := Headers.AnswerWith s (declarations work) (Required s work)

theorem typing_iff : Typing s work w ↔ ∃ ρ, Joint s work ρ ∧ table s ρ = w := by
  constructor
  · rintro ⟨⟨ρ,ok,rfl⟩,all⟩
    exact ⟨ρ,⟨ok,fun a h => all a (Array.mem_toList.mpr h)⟩,rfl⟩
  · rintro ⟨ρ,⟨m,all⟩,rfl⟩
    exact ⟨⟨ρ,m,rfl⟩,fun a h => all a (Array.mem_toList.mp h)⟩

theorem compatible_iff : Compatible s work ↔ ∃ w, Typing s work w := by
  exact ⟨fun ⟨ρ,m⟩ => ⟨_,typing_iff.mpr ⟨ρ,m,rfl⟩⟩,fun ⟨_,ok⟩ => let ⟨ρ,m,_⟩ := typing_iff.mp ok; ⟨ρ,m⟩⟩

theorem Admissible.compatible (h : Admissible s work) : Compatible s work := compatible_iff.mpr (Output.inhabited h)

theorem required : Required s work a t ↔ ∀ w, Typing s work w → Setup.position a w = some t :=
  Setup.required_iff ..

theorem forced (valid : Headers.slot s.plans a = some ann) :
    Required s work a t ↔ ∀ ρ, Joint s work ρ → ρ a = t := by
  simp [required,typing_iff,table,Output.slot,valid]

theorem proposed (p : Program s work) (ok : Compatible s work) :
    Headers.Answer s (declarations work) = Proposal s work := by
  funext a t
  unfold Headers.Answer Proposal Headers.AnswerWith
  by_cases hole : Headers.slot s.plans a = some none
  · simp only [Headers.Determines,models p ok,forced hole]
  · simp only [hole,false_and,or_false]

theorem supplies (p : Program (specification work env ts) work) (ok : Compatible (specification work env ts) work) :
    Headers.Supplies work env ts (Proposal (specification work env ts) work) := by
  rw [←proposed p ok]
  exact (recognizes p ok).supplies

theorem discovery (legal : Headers.LegalHeaders work env ext) (p : Program (specification work env ts) work)
    (ok : Compatible (specification work env ts) work) :
    ∃ checker z, prepare work env ext ts = .ok checker ∧ privateInputs (declarations work) checker.problem = .ok () z ∧
      Setup.Known z = Proposal (specification work env ts) work := by
  obtain ⟨c,z,prep,run⟩ := (Headers.setup_iff work env ext ts).mpr legal
  exact ⟨c,z,prep,run,Setup.answers (supplies p ok) prep run⟩

end ViveProofs.Inference.Bodies.Declarations
