-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Manifest.Finish

/-! The last step of acquisition checks each scheme against the
    complete shared namespace, including both source forms. -/
namespace ViveProofs.Effects.Package.Manifest
open Vive.Surface Vive.Surface.Package
open Vive.Surface.Package.Manifest (complete)
open Vive.Core.Result (bind_ok)
open Std (HashMap)

def Reserved (m : Interface) (k : String) :=
  k ∉ m.members ∧ k ∉ m.types ∧ k ∉ m.core ∧ k ∉ m.forwards

private def check (m : Interface) (row : String × SourceScheme) (_ : Unit) : Result (ForInStep Unit) := do
  if m.members.contains row.1 || m.types.contains row.1 || m.core.contains row.1 || m.forwards.contains row.1 then
    throw s!"{m.name}: duplicate shared scheme declaration {row.1}"
  m.bindScheme row.2.unit.declarations[0]!
  return .yield ()

private theorem valid (rows : List (String × SourceScheme)) (ok : forIn rows () (check m) = .ok ()) :
    ∀ x ∈ rows, Reserved m x.1 := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    unfold check at ok
    split at ok <;> try contradiction
    rename_i clear
    have left : Reserved m x.1 := by simpa [Reserved,HashMap.mem_iff_contains,and_assoc] using clear
    simp only [pure_bind,bind_assoc] at ok
    obtain ⟨_,_,ok⟩ := bind_ok ok
    intro y hit
    rcases List.mem_cons.mp hit with rfl|seen
    · exact left
    · exact ih ok _ seen

theorem reserved (run : complete m units = .ok out) {n : String} (hit : n ∈ out.schemes) : Reserved out n := by
  have checks : forIn out.schemes () (check out) = .ok () := by
    unfold complete at run
    by_cases blank : (Vive.Surface.Package.Manifest.finalizerNames m).isEmpty <;> simp only [blank,Bool.false_eq_true,↓reduceIte,pure_bind] at run
    · obtain ⟨⟨⟩,pass,run⟩ := bind_ok run
      cases run; exact pass
    · obtain ⟨_,_,run⟩ := bind_ok run
      obtain ⟨⟨⟩,pass,run⟩ := bind_ok run
      cases run; exact pass
  rw [HashMap.forIn_eq_forIn_toList] at checks
  exact valid _ checks (n,_) (HashMap.mem_toList_iff_getElem?_eq_some.mpr (HashMap.getElem?_eq_some_getElem (h' := hit)))

end ViveProofs.Effects.Package.Manifest
