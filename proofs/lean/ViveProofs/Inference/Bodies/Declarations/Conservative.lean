-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Declarations.Claims

/-! Adding the eligible types forced by joint source typings to
    the written declarations preserves exactly the ground
    tables and demand lists that type the procedure group. -/
namespace ViveProofs.Inference.Bodies.Declarations
open Vive.Surface Vive.Surface.Elaboration Unification

open Setup (Declared)

theorem includes : Output.Includes s (Proposal s work) := fun _ _ h => .inl h

theorem compatible_family (j : Joint s work ρ) : Setup.Extends (Proposal s work) ρ := by
  intro a t p
  rcases p with d | ⟨open_,_,fixed⟩
  · exact j.1 a t d
  · exact (forced open_).mp fixed ρ j

theorem conservative : Output.Typing s work (Proposal s work) = Typing s work := by
  funext w
  apply propext
  constructor
  · rintro ⟨⟨ρ,fam,place⟩,terms⟩
    exact ⟨⟨ρ,Output.respects includes fam,place⟩,terms⟩
  · intro all
    obtain ⟨ρ,j,table_⟩ := typing_iff.mp all
    exact ⟨⟨ρ,compatible_family j,table_⟩,all.2⟩

theorem position : Setup.Required s work (Proposal s work) = Required s work := by
  funext a t
  apply propext
  rw [Setup.required_iff,required]
  change (∀ w, Output.Typing s work (Proposal s work) w → _) ↔ _
  rw [conservative]

theorem solution {s : Headers.Schema} {work : Array Work} (h : Group.Joint s.env none w work.toList ds) :
    Setup.Environments s (Proposal s work) w ↔ Setup.Environments s (Declared s) w := by
  have ok := congrFun (conservative (s := s) (work := work)) w
  unfold Output.Typing Typing at ok
  have mem : ∃ ds, Group.Joint s.env none w work.toList ds := ⟨ds,h⟩
  simpa [Output.Typing,Group.whole_iff,mem] using ok

theorem domain {s : Headers.Schema} {work : Array Work} :
    Setup.Environments s (Proposal s work) w ∧ Setup.rule s work w ty ds ↔
      Setup.Environments s (Declared s) w ∧ Setup.rule s work w ty ds :=
  and_congr_left fun has => solution has

theorem decision : Setup.Admissible s work (Proposal s work) = Admissible s work := by
  simp only [Admissible,Setup.Admissible,PrincipalType,IsPrincipal,←and_imp,domain]

private theorem view : Output.Exact s work ans z ↔ Output.Principal s work ans z.functions ∧
    ∀ w, Output.Typing s work ans w ↔ w = Output.ofEnv z.types :=
  ⟨fun h => ⟨h.contracts,h.table⟩,fun h => ⟨h.1,h.2⟩⟩

theorem output : Output.Exact s work (Proposal s work) z ↔ Output.Exact s work (Declared s) z := by
  simp only [view,Output.Principal,decision,position,conservative,Admissible,Required,Typing]

end ViveProofs.Inference.Bodies.Declarations
