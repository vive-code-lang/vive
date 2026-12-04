-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Nominal
import ViveProofs.CoreSyntax.Resolved.Slots

/-! A nominal field has a resolved type and an initialized value.
    Both field markers bind the next field only, in either order. -/
namespace ViveProofs.CoreSyntax.Physical.Nominal
open Vive.Core (Field Slot TypeScope)
open Vive.Frontend (RecordSource)
open Header (bind_iff)

def Slots (scope : TypeScope) (params : List String) (loc : String) := Types.Each (Resolved.TypedSlot scope params loc)

theorem slots_iff (scope : TypeScope) : ws.mapM (Vive.Frontend.Header.slot scope.resolve params loc) = .ok ss ↔
    Slots scope params loc ws ss := by
  rw [Types.each_iff]
  exact ⟨fun h => h.imp (fun _ _ _ e => (Resolved.slot_iff _).mp e),
    fun h => h.imp (fun _ _ _ e => (Resolved.slot_iff _).mpr e)⟩

def Marker (x : String) := x = "order" ∨ x = "read"
theorem marker_iff (x : String) : RecordSource.isMarker x ↔ Marker x := by simp [RecordSource.isMarker,Vive.Source.RecordMembers.isMarker,Marker,or_comm]

def SlotForm (scope : TypeScope) (r : RecordSource) (x : String) (s : Slot) :=
  Resolved.TypedSlot scope r.params r.location x s ∧ s.origins = none ∧ s.live

theorem field_iff (scope : TypeScope) : RecordSource.readField scope.resolve raw x = .ok s ↔ SlotForm scope raw x s := by
  unfold RecordSource.readField SlotForm
  rw [bind_iff]
  constructor
  · rintro ⟨a,read,done⟩
    cases os : a.origins <;> cases live : a.live <;>
      simp [os,live,throw,bind,Except.bind,pure,Except.pure] at done
    cases done
    exact ⟨(Resolved.slot_iff scope).mp read,os,live⟩
  · rintro ⟨type,os,live⟩
    exact ⟨s,(Resolved.slot_iff scope).mpr type,by simp [os,live]; rfl⟩

def mark (marks : List String) (s : Slot) := {s.toField with isOrderField := marks.contains "order"}
def readable (marks : List String) (s : Slot) := if "read" ∈ marks then [s.name] else []

inductive Fields (scope : TypeScope) (raw : RecordSource) :
    List String → List String → List Field → List String → Prop
  | done : Fields scope raw [] [] [] []
  | flag (m : Marker x) (fresh : x ∉ marks) (next : Fields scope raw ws (x :: marks) fs rs) :
      Fields scope raw (x :: ws) marks fs rs
  | field (plain : ¬Marker x) (item : SlotForm scope raw x slot) (next : Fields scope raw ws [] fs rs) :
      Fields scope raw (x :: ws) marks (mark marks slot :: fs) (readable marks slot ++ rs)

theorem Fields.visible (h : Fields scope raw ws marks fs rs) : rs.Sublist (fs.map Field.name) := by
  induction h with
  | done => exact .slnil
  | flag _ _ _ ih => exact ih
  | field _ _ _ ih =>
    unfold readable
    split
    · exact .cons₂ _ ih
    · exact .cons _ ih

end ViveProofs.CoreSyntax.Physical.Nominal
