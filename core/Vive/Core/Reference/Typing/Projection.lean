-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Frame
import Vive.Core.Reference.FrameOccupancy.Projection

/-! The indices admitted by nominal type projection select the same
    nested runtime fields through either a value or a reference. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (layout selectFields selected)

private theorem field_layout (hit : Env.projectField g base i = some t) :
    ∃ ts, layout g.records base = .product ts ∧ ts[i]? = some t := by
  unfold Env.projectField at hit
  cases base <;> try contradiction
  rename_i name args
  obtain ⟨r, found, hit⟩ := Option.bind_eq_some.mp hit
  obtain ⟨f, read, hit⟩ := Option.bind_eq_some.mp hit
  obtain ⟨_, accessible, value⟩ := Option.bind_eq_some.mp hit
  cases value
  have allowed : r.cases.isEmpty ∧ r.canReadFieldFrom (some g.caller.origin) f.name := by
    unfold guard at accessible
    split at accessible
    · exact Bool.and_eq_true_iff.mp (by assumption)
    · cases accessible
  have plain : r.isHostOwned = false := by
    cases owned : r.isHostOwned
    · rfl
    · simp [Record.canReadFieldFrom, Record.canOpenFrom, owned] at allowed
  refine ⟨(r.fieldsAt args).map (·.ty), ?_, by simp [read]⟩
  have record_ : g.records.find? (·.name == name) = some r := by simpa [Env.record, findDecl?] using found
  simp only [layout, record_, plain, Bool.false_eq_true, ↓reduceIte, allowed.1]

private theorem fields_layout (hit : indices.foldlM (Env.projectField g) base = some t) :
    selectFields g.records (layout g.records base) indices = some (layout g.records t) := by
  induction indices generalizing base with
  | nil => cases hit; simp [selectFields]
  | cons i rest ih =>
    obtain ⟨_, here, next⟩ := Option.bind_eq_some.mp hit
    obtain ⟨ts, outer, field⟩ := field_layout here
    simp only [outer, selectFields, field, Option.bind_some]
    exact ih next

theorem project_layout (ok : Env.project g i path = some t) :
    selected g.records (.data (layout g.records (g.ty i))) path = some (layout g.records t) := by
  obtain ⟨slot, here, ok⟩ := Option.bind_eq_some.mp ok
  have ty : g.ty i = slot.ty := by simp [Env.ty, Env.slot, here]
  rw [ty]
  obtain ⟨_, permitted, fields⟩ := Option.bind_eq_some.mp ok
  cases indirect : path.indirect <;> simp only [indirect, Bool.false_eq_true, ↓reduceIte] at fields
  · simpa [selected, FrameOccupancy.Composition.Fact.kind, indirect] using fields_layout fields
  · simp [indirect, guard] at permitted
    cases type_ : slot.ty <;> simp [type_] at permitted
    rw [type_] at fields
    simpa [selected, layout, FrameOccupancy.Composition.Fact.kind, indirect, Ty.referent] using fields_layout fields

end Vive.Core.Reference.Typed
