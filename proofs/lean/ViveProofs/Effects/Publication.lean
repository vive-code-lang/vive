-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Authority
import ViveProofs.Parser.Declarations.Effects

namespace ViveProofs.Effects
open Vive.Surface

/-- Names carried by the authored tokens, preserving their order. -/
def mask (bound : Option (Array Token)) := (bound.getD #[]).map (·.text)

def Mask (xs : Array String) := xs = #[] ∨ xs = #["spawn"]

theorem parsed_mask (read : ViveProofs.Parser.Declarations.Effects s bound t) : Mask (mask bound) := by
  cases read <;> simp [mask,Mask, *]

def grants (bound : Option (Array Token)) : Array String :=
  if "spawn" ∈ mask bound then #["spawn"] else #[]

theorem mask_grants (form : Mask (mask bound)) : grants bound = mask bound := by
  rcases form with h|h <;> simp [grants,h]

theorem mask_iff (row : CheckedFunction) : Declared row ↔ "spawn" ∈ mask (Vive.Surface.Effects.annotation row) := by
  unfold Declared mask
  cases Vive.Surface.Effects.annotation row <;> simp

theorem Admits.mask (run : Admits units ext pub out) (mem : row ∈ out.functions) : Mask row.effects := by
  obtain ⟨env,m,checked,made,reported_,_,same⟩ := run
  obtain ⟨g,member,_,effects⟩ := same.member mem
  rw [←effects]
  rw [(check_success.mp reported_).2] at member
  obtain ⟨raw,here,rfl⟩ := Array.mem_map.mp member
  unfold reported
  split
  · exact .inr rfl
  · obtain ⟨row,trace⟩ := ((Generation.check_prepared made).1.seeded raw here).derivation
    rw [trace.effects]
    split <;> simp [Mask]

theorem frontend_mask (ok : Frontend.admit graph provider opts = .ok front)
    (member : f ∈ front.checked.functions) : Mask f.effects :=
  (ordinary_frontend ok (ordinary_of_member ok member)).mask member

/-- Reported effects are exactly the singleton on a path to a spawn
    requirement and the empty set otherwise. -/
theorem reported_mask (ok : Frontend.admit graph provider opts = .ok front)
    (member : f ∈ front.checked.functions) :
    (f.effects = #["spawn"] ↔ NeedsSpawn front.checked f.decl.name.text) ∧
    (f.effects = #[] ↔ ¬NeedsSpawn front.checked f.decl.name.text) := by
  rw [←(frontend_effects ok).authority f member]
  rcases frontend_mask ok member with h|h <;> simp [h]

theorem Admits.grants (run : Admits units ext pub m) (mem : f ∈ m.functions) (bound : Bounded pub f) :
    f.effects = Effects.grants (Vive.Surface.Effects.annotation f) := by
  unfold Effects.grants
  simp only [←mask_iff,←run.source.bounds f mem bound]
  rcases run.mask mem with h|h <;> simp [h]

theorem reported_grants (ok : Frontend.admit graph provider opts = .ok front)
    (member : f ∈ front.checked.functions) (bounded : Bounded front.linked.publicDeclarations f) :
    f.effects = grants (Vive.Surface.Effects.annotation f) :=
  (ordinary_frontend ok (ordinary_of_member ok member)).grants member bounded

end ViveProofs.Effects
