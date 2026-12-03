-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Allocation
import ViveProofs.Inference.Headers.Policy

/-! Success of compositional elaboration steps. Agreement checks can
    inspect an evolving solver, while header validation depends on
    the original environment and the preceding formal names. -/

namespace ViveProofs.Inference.Headers

open Vive.Surface Vive.Surface.Elaboration
open Unification

open ViveProofs.Parser (Reads reads_bind)

def Can (op : Solve α) (q : Problem) := ∃ x z, Reads op q x z

theorem can_bind (action : Solve α) (f : α → Solve β) (q : Problem) :
    Can (action >>= f) q ↔ ∃ x z, Reads action q x z ∧ Can (f x) z := by
  constructor
  · rintro ⟨_, _, h⟩
    obtain ⟨x, z, one, two⟩ := (reads_bind ..).mp h
    exact ⟨x, z, one, _, _, two⟩
  · rintro ⟨x, z, one, _, _, two⟩
    exact ⟨_, _, (reads_bind ..).mpr ⟨x, z, one, two⟩⟩

theorem can_then (action : Solve α) (f : α → Solve β) (q : Problem)
    (continuation : ∀ x z, Reads action q x z → (Can (f x) z ↔ target)) :
    Can (action >>= f) q ↔ Can action q ∧ target := by
  rw [can_bind]
  exact ⟨fun ⟨x, z, a, b⟩ => ⟨⟨x, z, a⟩, (continuation x z a).mp b⟩,
    fun ⟨⟨x, z, a⟩, b⟩ => ⟨x, z, a, (continuation x z a).mpr b⟩⟩

theorem can_final (action : Solve α) (f : α → Solve β) (q : Problem)
    (last : ∀ x z, Can (f x) z) : Can (action >>= f) q ↔ Can action q :=
  (can_then (target := True) action f q (fun x z _ => iff_true_intro (last x z))).trans (by simp)

theorem can_get (next : Problem → Solve α) (q : Problem) : Can (get >>= next) q ↔ Can (next q) q := Iff.rfl
theorem can_pure (a : α) (q : Problem) : Can (pure a) q := ⟨a, q, rfl⟩
theorem can_modify (f : Problem → Problem) (q : Problem) : Can (modify f) q := ⟨(), f q, rfl⟩
theorem can_fresh (ty : Option Ty) (q : Problem) : Can (fresh ty) q :=
  ⟨(q.store.fresh ty).1, {q with store := (q.store.fresh ty).2}, rfl⟩
theorem can_lift (r : Except String α) (q : Problem) : Can (liftM r) q ↔ Succeeds r := by
  cases r with
  | ok a => exact ⟨fun _ => ⟨a, rfl⟩, fun _ => ⟨a, q, rfl⟩⟩
  | error =>
    constructor
    · rintro ⟨_, _, h⟩; cases h
    · rintro ⟨_, h⟩; cases h

theorem can_map (op : Solve α) (f : α → β) (q : Problem) : Can (f <$> op) q ↔ Can op q := by
  rw [← LawfulMonad.bind_pure_comp]
  exact can_final _ _ _ (fun _ _ => can_pure ..)

theorem can_return (act : Solve α) (result : α → β) (q : Problem) :
    Can (act >>= fun a => pure (result a)) q ↔ Can act q := can_final _ _ _ (fun _ _ => can_pure ..)

theorem can_unit (act : Solve Unit) (q : Problem) : Can act q ↔ ∃ z, Reads act q () z :=
  ⟨fun ⟨_, z, h⟩ => ⟨z, h⟩, fun ⟨z, h⟩ => ⟨(), z, h⟩⟩

theorem Can.each {f : α → Solve β} (h : ∀ a q, Can (f a) q) (xs : Array α) (q : Problem) : Can (xs.mapM f) q := by
  have list (xs : List α) (q : Problem) : Can (xs.mapM f) q := by
    induction xs generalizing q with
    | nil => exact can_pure ..
    | cons x xs ih =>
      rw [List.mapM_cons, can_final _ _ _ (by intro _ z; rw [can_return]; exact ih z)]
      exact h _ _
  have ok := list xs.toList q
  rw [← Array.toList_mapM, can_map] at ok
  exact ok

theorem addParameter_iff (w : Work) (env : TypeEnv) (native : Bool) (acc) (p : ParamDecl) (q : Problem) :
    Can (w.addParameter env native acc p) q ↔ p.name.text ∉ acc.2 ∧ ParameterOK w env native p := by
  unfold Work.addParameter
  obtain ⟨ps, seen⟩ := acc
  dsimp only
  rw [Std.HashSet.mem_iff_contains]
  split
  · rename_i yes
    simp only [yes, not_true_eq_false, false_and, iff_false]
    rintro ⟨_, _, h⟩
    cases h
  · rename_i no
    simp only [pure_bind, can_get, no, Bool.false_eq_true, not_false_eq_true, true_and]
    rw [can_final _ _ _ (by intro _ _; rw [can_return]; exact can_fresh ..), can_lift]
    exact parameter_iff ..

end ViveProofs.Inference.Headers
