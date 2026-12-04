-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Output.Signatures

/-! For a procedure selected by both source judgments, the
    application contract is the ordered signature from the same
    family of source types. -/
namespace ViveProofs.Inference.Bodies.Declarations
open Vive.Surface Vive.Surface.Elaboration Unification

def Head (s : Headers.Schema) (n : Token) :=
  Discovery.Unambiguous s.language n ∧ Calls.Named s.language.calls n .unknown ∧ ∃ p, s.plans n.text = some p

def Resolves (allowed : Token → Prop) (hs : Discovery.Contracts) (w : World) :=
  ∀ n, allowed n → ∀ inputs ret, hs n inputs ret ↔ w.procedures n.text = some ⟨inputs,ret⟩

theorem Resolves.install (h : Resolves allowed hs w) : Resolves allowed hs (Blocks.install w n ty idx) := h
theorem Resolves.initial (h : Resolves allowed hs w) : Resolves allowed hs (Group.initial w) := h
theorem Resolves.transfer (h : Resolves allowed hs w) (eq : v.procedures = w.procedures) : Resolves allowed hs v := by
  unfold Resolves
  rw [eq]; exact h

private theorem applies (ord : Calls.Named s.language.calls n .unknown) (found : rows n.text = some g) :
    Headers.Applies s rows n inputs ret ↔ Headers.types g = inputs ∧ g.result = ret := by
  constructor
  · intro claim
    cases claim with
    | procedure _ hit => cases Option.some.inj (found.symm.trans hit); exact ⟨rfl,rfl⟩
    | lanes _ no _ _ => rw [found] at no; cases no
    | record h => simp [Calls.Named,ord.1.1] at h
    | conversion h _ => simp [Calls.Named,ord.1.2] at h
    | template h _ => rw [Calls.Named,ord.2.1] at h; cases h.2
  · rintro ⟨rfl,rfl⟩; exact .procedure ord found

theorem resolves (s : Headers.Schema) (ρ : Headers.Family) :
    Resolves (Head s) (Headers.Applies s (Headers.assignment s.plans ρ)) (Setup.incoming s.plans ρ) := by
  rintro t ⟨_,head,p,found⟩ params ret
  have row : Headers.assignment s.plans ρ t.text = some (Headers.ground ρ t.text p) := by simp [Headers.assignment,found]
  rw [applies head row]
  simp [Setup.incoming,row,Setup.ofGround]

theorem resolves_clear (s : Headers.Schema) (ρ : Headers.Family) :
    Resolves (Head s) (Headers.clear s.language (Headers.Applies s (Headers.assignment s.plans ρ))) (Setup.incoming s.plans ρ) := by
  intro t h params ret
  simp [Headers.clear,h.1,resolves s ρ t h params ret]

end ViveProofs.Inference.Bodies.Declarations
