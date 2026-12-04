-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Specialization.Library
import ViveProofs.Typing.Producer.Images

/-! The concrete image built for rechecking combines reified calls and structural key workers. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

open KeyLower
open ViveProofs.Typing.Producer

def Fresh (line : Line) := line.words.headD "" ∉ heads

theorem Grounded.lift (h : Grounded d) (names : layout d ⊆ layout next)
    (rows : ∀ x ∈ next.body, x ∈ d.body ∨ Fresh x) : Grounded next := by
  intro row mem
  obtain old|new := rows _ mem
  · exact (h _ old).mono (fun _ word => visible_iff.mpr (names (visible_iff.mp word)))
  exact Ground.plain new

theorem Grounded.same (h : Grounded d) (names : layout d = layout next) (body : d.body = next.body) : Grounded next :=
  h.lift (fun _ m => names ▸ m) (fun _ m => .inl (body.symm ▸ m))

private theorem hidden (h : Draft d) : Draft {d with isPrivate := false} := by
  rcases h with h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  exact .inr (.inr (h.same rfl rfl))

def Source (p : Checked) := Clones.Sources p ∧ ∀ q ∈ p.procs, Origin q

theorem Source.of_check (ok : Vive.Core.check src = .ok p) : Source p := by
  obtain ⟨_,made⟩ := check_bodies ok
  exact ⟨Check.Homes.accepted ok,fun _ mem => ⟨reifiable made mem,Working.accepted ok mem⟩⟩

def Seeds (p : Program) := ∀ d ∈ p.procs, d.floatFamily = false ∧ Draft d ∧ Working.Registered d

theorem built (ok : Source p) (lib : req = [] ∨ Library)
    (made : ConcreteImage.build p name all req = .ok image) : Seeds image.program := by
  have ready := Images.built made ok.1 (lib.imp_right Library.headers)
  intro d mem
  refine ⟨(ready _ mem).2,?_⟩
  obtain ⟨_,body,run⟩ := bind_ok made
  obtain ⟨_,helpers,run⟩ := bind_ok run
  cases run
  obtain clone_|helper := List.mem_append.mp mem
  · obtain ⟨v,hit,rfl⟩ := List.mem_map.mp clone_
    obtain ⟨⟨_,_⟩,_,copied⟩ := mapM_produced body hit
    have local_ := clone_ground copied ok.2
    split <;> first | exact local_ | exact ⟨hidden local_.1,local_.2⟩
  have src := generated helpers helper lib
  exact ⟨.inr (.inr src.1),src.2⟩

end ViveProofs.Execution.Specialization
