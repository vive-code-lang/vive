-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Definitions
import ViveProofs.Effects.Api.Payload
import ViveProofs.Effects.Api.Selection

/-! The effects field in the public API and the actual payload consumed
    by the fingerprint. `none` encodes absence; `some #[]` encodes an
    explicit empty array. -/
namespace ViveProofs.Effects.Api
open Vive.Surface
open Driver (Interface apiFingerprint)
open ViveProofs.Json (field?)

theorem omitted : encoded none = none := rfl

theorem empty : encoded (some #[]) = some (.arr #[]) := rfl

theorem grant (t : Token) : encoded (some #[t]) = some (.arr #[.str t.text]) := by rfl

def definition? (j : Lean.Json) (name : String) := (field? j "functions").bind (field? · name)

theorem HasRows.definition (h : HasRows i fs j) : definition? j key = field? (functionObject i fs) key := by
  unfold definition?
  rw [h.2]; rfl

private theorem from_object (read : field? (functionObject i fs) n = some value) : ∃ f, (n,f) ∈ fs ∧ Correct f value := by
  have got := Json.member_of_get read
  obtain ⟨⟨key,f⟩,mem,eq,ok⟩ := (definitions i fs).mem_right (Array.mem_toList.mp got)
  cases eq
  exact ⟨f,mem,ok⟩

private theorem in_object (mem : (n,f) ∈ fs) (i : Interface) : ∃ value, field? (functionObject i fs) n = some value := by
  obtain ⟨⟨_,v⟩,hit,eq,_⟩ := (definitions i fs).mem_left mem
  cases eq
  exact Option.isSome_iff_exists.mp ((Json.has_key _ _).mpr ⟨v,Array.mem_toList.mpr hit⟩)

theorem definition_iff {i : Interface} (run : i.api request = .ok result) :
    (definition? result n).isSome ↔ ∃ f, Selected i request n f := by
  obtain ⟨_,_,out⟩ := output run
  obtain ⟨_,select⟩ := out.selection
  rw [out.after.definition,Option.isSome_iff_exists]
  constructor
  · rintro ⟨_,found⟩
    obtain ⟨f,mem,_⟩ := from_object found
    exact ⟨f,(selection select).mp mem⟩
  · rintro ⟨f,chosen⟩
    exact in_object ((selection select).mpr chosen) i

structure Field (payload result : Lean.Json) (n : String) (bound : Option (Array Token)) : Prop where
  row : ∃ value, definition? payload n = some value ∧ definition? result n = some value ∧
    field? value "effects" = encoded bound
  fingerprint : field? result "fingerprint" = some (.str (apiFingerprint payload))

/-- A selected callable's public field records exactly its authored
    bound, in both the fingerprint input and the returned document. -/
theorem effect_field {i : Interface} (run : i.api request = .ok result) (selected : Selected i request n f) :
    ∃ doc, i.contract request = .ok doc ∧ Field doc result n (Vive.Surface.Effects.annotation f) := by
  obtain ⟨fs,doc,out⟩ := output run
  obtain ⟨_,select⟩ := out.selection
  obtain ⟨value,hit⟩ := in_object ((selection select).mpr selected) i
  obtain ⟨_,mem,ok⟩ := from_object hit
  cases selected.unique ((selection select).mp mem)
  exact ⟨doc,out.contract,⟨value,out.before.definition.trans hit,out.after.definition.trans hit,ok.2⟩,out.fingerprint⟩

end ViveProofs.Effects.Api
