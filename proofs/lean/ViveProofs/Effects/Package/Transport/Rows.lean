-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Transport.Member

namespace ViveProofs.Effects.Package.Transport
open Vive.Surface.Package
open Lean (toJson)
open ViveProofs.Json (field?)

def exported (m : Interface) := m.order.filterMap fun n => m.members[n]?.bind fun f => if f.public then some f else none

def rows (m : Interface) := (exported m).map (tagged m)

theorem exported_iff : f ∈ exported m ↔ ∃ n ∈ m.order, m.members[n]? = some f ∧ f.public := by
  have one (x : Option Member) : (x.bind (fun f => if f.public then some f else none)) = some f ↔ x = some f ∧ f.public := by
    cases x <;> simp [Option.bind]
    constructor
    · rintro ⟨pub,rfl⟩; exact ⟨rfl,pub⟩
    · rintro ⟨rfl,pub⟩; exact ⟨pub,rfl⟩
  simp [exported,one]

private def Carries (k : String) (v j : Lean.Json) := Json.Object j ∧ field? j k = some v

private theorem Carries.set (h : Carries k v j) (other : k ≠ name) : Carries k v (j.setObjVal! name x) := by
  exact ⟨h.1.set _ _,by rw [Json.get_set h.1,if_neg other]; exact h.2⟩

private theorem append_when (c : Prop) [Decidable c] (other : k ≠ name) (h : Carries k v j) :
    Carries k v (if c then j else j.mergeObj (Lean.Json.mkObj [(name,x)])) := by
  rw [Json.merge_field h.1]
  split <;> first | exact h | exact h.set other

private theorem set_when (c : Prop) [Decidable c] (other : k ≠ name) (h : Carries k v j) :
    Carries k v (if c then j else j.setObjVal! name x) := by split <;> first | exact h | exact h.set other

private theorem carries (m : Interface) : Carries "functions" (toJson (rows m)) m.api ∧
    Carries "module" (.str m.name) m.api ∧ Carries "package" (.str m.package) m.api := by
  refine ⟨?_,?_,?_⟩
  all_goals
    unfold Interface.api
    dsimp only [Id.run,bind,pure]
    repeat' first | apply append_when | apply set_when | decide
    refine ⟨Json.object _,?_⟩
    rw [Json.get]
    rfl

theorem address (m : Interface) : m.api.getObjValAs? String "module" = .ok m.name ∧
    m.api.getObjValAs? String "package" = .ok m.package := by
  obtain ⟨_,mod,pkg⟩ := carries m
  rw [Json.decoded mod.2,Json.decoded pkg.2]
  exact ⟨rfl,rfl⟩

/-- The functions array consists exactly of public members in the
    module's stored order, each tagged by its physical symbol. -/
theorem array (m : Interface) : m.api.getObjValAs? (Array Lean.Json) "functions" = .ok (rows m) := by
  rw [Json.decoded (carries m).1.2,Json.documents]

end ViveProofs.Effects.Package.Transport
