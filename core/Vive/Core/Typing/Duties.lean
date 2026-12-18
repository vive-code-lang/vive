-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Components
import Vive.Core.Typing.Records

/-! A finite permission annotation can refer back to itself through
    recursively owned records. Each member must justify all its immediate
    children. This avoids any recursive unfolding of nominal declarations
    inside the verifier. -/
namespace Vive.Core.Typing

open Requirements (Property)

abbrev Permit := Property × Ty
abbrev Permissions := Std.HashSet Permit

def Closed (rs : List Record) (used : Permissions) : Prop :=
  ∀ v ∈ used.toList, Found (v.1.children rs v.2) fun children => ∀ t ∈ children, (v.1,t) ∈ used

instance : Decidable (Closed rs used) := by unfold Closed; infer_instance

inductive Component (rs : List Record) (k : Property) (root : Ty) : Ty → Prop
  | here : Component rs k root root
  | child : Component rs k root t → k.children rs t = some children → u ∈ children → Component rs k root u

/-- Even through cycles, no finite path from an authorized operation can
    reach a component forbidden by its structural rule. -/
theorem Closed.components (h : Closed rs used) (permitted : (k,root) ∈ used) (path : Component rs k root t) :
    (k,t) ∈ used ∧ ∃ children, k.children rs t = some children := by
  have mem : (k,t) ∈ used := by
    induction path with
    | here => exact permitted
    | child _ edge item ih =>
      obtain ⟨_,found,all⟩ := h _ (Std.HashSet.mem_toList.mpr ih)
      cases Option.some.inj (found.symm.trans edge)
      exact all _ item
  obtain ⟨_,hit,_⟩ := h _ (Std.HashSet.mem_toList.mpr mem)
  exact ⟨mem, _, hit⟩

theorem derived_fields {k : Property} (use : k = .duplicate ∨ k = .forget)
    (read : k.children rs (.named name args) = some ts) :
    ∃ r, findDecl? rs Record.name name = some r ∧ r.isHostOwned = false ∧ r.isScoped = false ∧
      ts = (r.fieldsAt args).map Field.ty := by
  rcases use with rfl | rfl <;>
    simp +decide only [Property.children_eq,Property.step,ParamStep.children,ValueUse.step,
      Bool.false_eq_true,↓reduceIte,ParamStep.value] at read
  all_goals cases hit : findDecl? rs Record.name name <;> simp only [hit,bind,Option.bind,guard] at read
  all_goals repeat' first | contradiction | split at read
  all_goals simp_all [Record.isScoped,ParamStep.expand,Except.toOption]

end Vive.Core.Typing
