-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Signature

namespace ViveProofs.Signatures
open Lean Vive.Surface Vive.Surface.Package Vive.Surface.Driver

def qualified (m : Interface) (name : String) := m.name ++ "." ++ name

def Public (m : Interface) (name : String) (f : Member) : Prop :=
  f.public = true ∧ name ∉ m.privateFinalizers

/-- An explicit name can refer to a physical implementation absent from the
    logical member table. Such a request has its own diagnostic. -/
def Physical (m : Interface) (name : String) : Prop :=
  name ∉ m.members ∧ name ∉ m.schemes

theorem checkPhysical_iff : checkPhysical m target name = .ok () ↔
    ¬ (target = qualified m name ∧ Physical m name) := by
  simp only [checkPhysical, qualified, Physical, Std.HashMap.mem_iff_contains, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true', Bool.not_eq_true, and_assoc]
  split <;> rename_i h <;> simp [h, failAt, pure, Except.pure]

theorem physical (found : Physical m name) : ∃ message,
    checkPhysical m (qualified m name) name =
      failAt m.path (Site.atPosition 1 1) "S_UNSUPPORTED" message := by
  simp only [Physical, Std.HashMap.mem_iff_contains, Bool.not_eq_true] at found
  obtain ⟨members, schemes⟩ := found
  simp [checkPhysical, qualified, members, schemes]
  exact ⟨_,rfl⟩

def ordinary (m : Interface) (f : Member) := callableInfo m f.name f.params f.result #[] f.effects

private theorem visible : (m.privateFinalizers.contains name || !f.public) = false ↔ Public m name f := by
  simp [Public, and_comm]

/-- A finalizer is hidden even if its member record says it is public. -/
theorem member_iff : memberInfo? m entry name f = .ok (some row) ↔
    Public m name f ∧ ordinary m f = row := by
  rw [← visible]
  cases flag : m.privateFinalizers.contains name || !f.public <;> simp only [memberInfo?, flag, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, true_and, false_and, iff_false]
  · change Except.ok (some (ordinary m f)) = Except.ok (some row) ↔ _
    simp
  · split <;> simp [failAt, bind, Except.bind, pure, Except.pure]

theorem skipped_iff : memberInfo? m entry name f = .ok none ↔
    ¬ Public m name f ∧ entry ≠ some (qualified m name) := by
  rw [← visible]
  cases flag : m.privateFinalizers.contains name || !f.public <;> simp only [memberInfo?, flag, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_false_eq_true, not_true_eq_false, false_and, true_and]
  · simp [bind, Except.bind, pure, Except.pure]
  · by_cases eq : entry = some (m.name ++ "." ++ name) <;> simp [eq, qualified, failAt, pure, Except.pure, bind, Except.bind]

theorem hidden (priv : ¬ Public m name f) : ∃ message,
    memberInfo? m (some (qualified m name)) name f =
      failAt m.path (Site.atPosition 1 1) "S_VISIBILITY" message := by
  have hide : (m.privateFinalizers.contains name || !f.public) = true := by
    rw [← visible] at priv
    cases flag : m.privateFinalizers.contains name || !f.public
    · contradiction
    · rfl
  simp only [memberInfo?, hide, qualified, beq_self_eq_true, ↓reduceIte]
  exact ⟨_,rfl⟩

def scheme (m : Interface) (s : SourceScheme) (row : SignatureInfo) : Prop :=
  ∃ d f, s.unit.declarations.toList = [d] ∧ d.value = .function f ∧
    callableInfo m d.name f.params f.result.get! f.typeParameters = row

theorem scheme_iff : schemeInfo m s = .ok row ↔ scheme m s row := by
  constructor
  · intro pass
    unfold schemeInfo at pass
    split at pass
    · rename_i d only
      split at pass
      · rename_i f body
        exact ⟨d,f,only,body,Except.ok.inj pass⟩
      · contradiction
    · contradiction
  · rintro ⟨d,f,only,body,rfl⟩
    simp only [schemeInfo, only, body]
    rfl

/-- A logical row has a visible source member or a numeric scheme. -/
inductive Published (m : Interface) (row : SignatureInfo) : Prop
  | member (hit : m.members[name]? = some f) (pub : Public m name f) (desc : ordinary m f = row)
  | numeric {name : String} (hit : m.schemes[name]? = some s) (desc : scheme m s row)

theorem Published.origin (h : Published m row) : row.file = m.origin ∧ row.public_ ∧ row.scope = "package" := by
  cases h with
  | member _ _ eq => cases eq; exact ⟨rfl,rfl,rfl⟩
  | numeric _ desc =>
    obtain ⟨_,_,_,_,rfl⟩ := desc
    exact ⟨rfl,rfl,rfl⟩

end ViveProofs.Signatures
