-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Projection

/-! The type of a selected variant agrees with its physical layout.
    A case tag crossing a word boundary needs a representable index. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (layout)

def WordTags (rs : List Record) := ∀ r ∈ rs, r.cases.length ≤ 2^64

def Variant (rs : List Record) (src : Ty) (tags : List (List Ty)) (borrowed : Bool) :=
  if borrowed then ∃ ty, src = .ref ty ∧ layout rs ty = .choice tags else layout rs src = .choice tags

private theorem variant (source : (ty matches .ref _) = borrowed) (shape : layout rs ty.referent = .choice tags) :
    Variant rs ty tags borrowed := by
  cases ty <;> cases source <;> first | exact shape | exact ⟨_, rfl, shape⟩

private theorem admit_guard {p : Prop} [Decidable p] (accepted : guard p = some v) : p := by
  unfold guard at accepted
  split at accepted <;> first | assumption | contradiction

theorem payload_layout (forms : RecordForms g.records) (ok : Env.payload g ty tag opening borrowed = some ts) :
    ∃ tags fs, Variant g.records ty tags borrowed ∧ tags[tag]? = some fs ∧
      (if borrowed then fs.map Ty.ref else fs) = ts ∧ (WordTags g.records → tag.toUInt64.toNat = tag) := by
  unfold Env.payload at ok
  obtain ⟨_, guard_, next⟩ := Option.bind_eq_some.mp ok
  have source := eq_of_beq (admit_guard guard_)
  dsimp only at next
  split at next <;> try contradiction
  rename_i n args type_
  obtain ⟨r, found, next⟩ := Option.bind_eq_some.mp next
  obtain ⟨_, guard_, fields⟩ := Option.bind_eq_some.mp next
  have valid : tag < r.cases.length := of_decide_eq_true (Bool.and_eq_true_iff.mp (admit_guard guard_)).1
  have lookup : g.records.find? (·.name == n) = some r := by simpa [Env.record, findDecl?] using found
  have member := List.mem_of_find?_eq_some lookup
  have someCases : r.cases.isEmpty = false := by cases e : r.cases <;> simp_all
  have plain : r.isHostOwned = false := Bool.eq_false_iff.mpr fun owned => by
    have empty := (forms r member).owned owned
    rw [someCases] at empty
    contradiction
  let f := fun t => (r.caseFields args t).map (·.1.ty)
  let tags := (List.range r.cases.length).map f
  have shape : layout g.records ty.referent = .choice tags := by
    rw [type_]
    simp only [layout, lookup, plain, someCases, Bool.false_eq_true, ↓reduceIte]
    rfl
  refine ⟨tags, f tag, variant source shape, by simp [tags, valid], ?_, ?_⟩
  · cases fields
    cases borrowed <;> simp [f, List.map_map, Function.comp_def]
  · intro fits
    have bound := Nat.lt_of_lt_of_le valid (fits r member)
    simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt bound]

end Vive.Core.Reference.Typed
