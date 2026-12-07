-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Inventory

/-! Instruction effects in source order in the actual CFG inventory. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
def atPC (deferred : Nat → Bool) (code : Array Vive.Core.Instr) (live : Array Bool) (ret : Vive.Core.Instr → List Nat)
    (clean : Thunk (List Nat)) (calls : Signatures) (retained : String → List Nat) (pc : Nat) :=
  if live[pc]?.getD false then footprint deferred pc code[pc]! (ret code[pc]!) clean calls retained else {}

private theorem accumulated (xs : List Nat) (init : σ)
    (step : (i : Nat) → i ∈ xs → σ → Id (ForInStep σ)) (read : σ → Array SiteEffects) (item : Nat → SiteEffects)
    (one : ∀ i h s, ∃ t, step i h s = .yield t ∧ read t = (read s).push (item i)) :
    (read (forIn' xs init step)).toList = (read init).toList ++ xs.map item := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨v,move,got⟩ := one x (by simp) init
    rw [List.forIn'_cons,move,Id.bind_eq]
    simp only
    rw [ih v _ (fun i h => one i (.tail _ h)),got]
    simp

private abbrev State := MProd (Array SiteEffects) (Array (List Edge))

private theorem fromEmpty (xs : List Nat) (ps : Array (List Edge))
    (step : (i : Nat) → i ∈ xs → State → Id (ForInStep State)) (item : Nat → SiteEffects)
    (one : ∀ i h s, ∃ t, step i h s = .yield t ∧ t.1 = s.1.push (item i)) :
    (forIn' xs ⟨#[],ps⟩ step).fst.toList = xs.map item :=
  accumulated xs ⟨#[],ps⟩ step (·.1) item one

theorem collected (code : Array Vive.Core.Instr) :
    (collect deferred code live ret clean calls retained).1.toList =
      (List.range code.size).map (atPC deferred code live ret clean calls retained) := by
  unfold collect
  simp only [Id.run,Id.bind_eq,Id.pure_eq]
  rw [Std.Range.forIn'_eq_forIn'_range']
  rw [fromEmpty (item:=atPC deferred code live ret clean calls retained)]
  · simp [Std.Range.size,List.range_eq_range']
  intro i hi s
  dsimp only
  have bound : i < code.size := by simpa [Std.Range.size] using hi
  simp only [atPC,getElem!_pos code i bound]
  cases live[i]?.getD false <;> exact ⟨_,rfl,rfl⟩

end ViveProofs.Optimization.Naming
