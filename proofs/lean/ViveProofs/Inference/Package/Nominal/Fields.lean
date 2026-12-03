-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Nominal.Bindings
import ViveProofs.Inference.Package.Nominal.Table

/-! Logical type rows contain exactly the reachable local
    declarations. They keep the source's export visibility. -/
namespace ViveProofs.Inference.Package.Nominal
open Vive.Surface Vive.Surface.Package

open Lean (toJson)
open Std (HashMap HashSet)
open Json (field? Carries)
open Json.Carries (append_when set_when)

def saved (m : Interface) := if m.typeBindings.isEmpty then none else some (nameObject m.typeBindings)
def definitions (m : Interface) := Lean.Json.mkObj (m.typeRows m.payload.names)
def labels (m : Interface) := m.payload.publicTypes.mergeSort

private theorem put_when (c : Prop) [Decidable c] (x : Lean.Json) (h : Carries k none j) :
    Carries k (if c then none else some x) (if c then j else j.setObjVal! k x) := by
  split
  · exact h
  · exact ⟨h.1.set _ _,by rw [Json.get_set h.1,if_pos rfl]⟩

structure Fields (m : Interface) : Prop where
  owners : field? m.api "typeBindings" = saved m
  definitions : field? m.api "types" = some (definitions m)
  publicTypes : field? m.api "public_types" = some (toJson (labels m))

theorem fields (m : Interface) : Fields m := by
  suffices h : Carries "typeBindings" (saved m) m.api ∧ Carries "types" (some (definitions m)) m.api ∧
      Carries "public_types" (some (toJson (labels m))) m.api from ⟨h.1.2,h.2.1.2,h.2.2.2⟩
  refine ⟨?_,?_,?_⟩
  all_goals
    unfold Interface.api Interface.encode
    dsimp only [Id.run,bind,pure,saved]
    with_reducible repeat' first | apply append_when | apply put_when | apply set_when | decide
    refine ⟨Json.object _,?_⟩
    rw [Json.get]
    rfl

theorem public_labels (m : Interface) : m.api.getObjValAs? (List String) "public_types" = .ok (labels m) := by
  rw [Json.decoded (fields m).publicTypes]
  change (Lean.fromJson? (α := Array String) (toJson (labels m).toArray)).map Array.toList = .ok (labels m)
  rw [Json.strings]
  rfl

def visibility (m : Interface) := HashSet.ofList (labels m)

theorem visible {m : Interface} {n : String} (hit : m.types[n]? = some d) : (visibility m).contains n = d.isPublic := by
  apply Bool.eq_iff_iff.mpr
  simp [visibility,labels,public_type,hit]

theorem definition_iff (m : Interface) (n : String) (j : Lean.Json) :
    field? (definitions m) n = some j ↔ Needs m n ∧ ∃ d, m.types[n]? = some d ∧ typeDeclJson d = j := by
  let xs := m.typeRows m.payload.names
  have mem (v : Lean.Json) : (n,v) ∈ xs ↔ Needs m n ∧ ∃ d, m.types[n]? = some d ∧ typeDeclJson d = v := by
    constructor
    · intro h
      obtain ⟨k,seen,entry⟩ := List.mem_filterMap.mp h
      obtain ⟨d,found,eq⟩ := Option.map_eq_some'.mp entry
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨(needs m).mp seen,d,found,rfl⟩
    · rintro ⟨need,d,found,rfl⟩
      exact List.mem_filterMap.mpr ⟨n,(needs m).mpr need,by simp [found]⟩
  refine ⟨fun h => (mem j).mp (Json.member_of_get h),fun h => Json.get_value ((mem j).mpr h) ?_⟩
  intro v seen
  obtain ⟨_,_,a,rfl⟩ := (mem v).mp seen
  obtain ⟨_,_,b,rfl⟩ := h
  cases Option.some.inj (a.symm.trans b)
  rfl

end ViveProofs.Inference.Package.Nominal
