-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Resources.Members
import ViveProofs.ABI.Resources.Selections
import ViveProofs.ABI.Resources.Branches

/-! For any represented resource, the shape's program clears
every owner descriptor and selects exactly its original owner
buffers in reverse declaration or array order. -/
namespace ViveProofs.ABI.Resources

open Vive.C.Resources
open Vive.Core.Reference (Value)

private def cleared (xs : List Entry) := (xs.map Entry.item).map Payload.cleared

private theorem fields (xs : List Entry) (h : ∀ e ∈ xs, Performs e.ty e.item) (pre : List Payload) :
    ((Shapes.ofList (xs.map Entry.ty)).plan pre.length).run (.pack (pre ++ xs.map Entry.item)) =
      some (.pack (pre ++ cleared xs),collect (xs.map Entry.item)) := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp h
    have a : ((Shapes.ofList (xs.map Entry.ty)).plan (pre.length+1)).run (.pack (pre ++ x.item :: xs.map Entry.item)) =
        some (.pack (pre ++ x.item :: cleared xs),collect (xs.map Entry.item)) := by
      simpa [List.append_assoc] using ih rest (pre ++ [x.item])
    exact followed a (field pre (cleared xs) head)

private theorem elements (xs : List Entry) (h : ∀ e ∈ xs, Performs elem e.item) :
    reverse elem.plan.run (xs.map Entry.item) = some (cleared xs,collect (xs.map Entry.item)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp h
    unfold Performs at head
    simp [reverse,head,ih rest,cleared,collect,join]

private theorem stored (s : Storage) (cast : String) (visit : Bool) (data : List Payload)
    (view : View s data xs v) (all : ∀ e ∈ xs, Performs t e.item) :
    Performs (.store s.kind cast visit t) (.storage s (.ofList data)) := by
  have picks : marked s.mask data = s.select data := view.masked.trans view.selected.symm
  have take (x) (hit : x ∈ marked s.mask data) :
      t.plan.runBy retire x = some (x.cleared,x.trace) := by
    obtain ⟨e,live,rfl⟩ := List.mem_map.mp (view.masked ▸ hit)
    exact all e live
  have pass := walk_spec (fun x => Plan.runBy retire t.plan x) _ _ _ _ view.room take
  rw [picks] at pass
  have order (items : List Payload) : trail Payload.trace items = collect items := by
    induction items <;> simp_all [trail,collect,join]
  rw [order] at pass
  cases hit : t.plan.guardType cast visit with
  | some name =>
    simp [Performs,Shape.plan,Plan.run,Plan.runBy,hit,guard,Storage.dispose,pass,Payload.cleared,Storage.released,Storage.snapshot]
    rfl
  | none =>
    have no : t.plan = .done := by
      by_cases h : t.plan = .done
      · exact h
      · simp [Plan.guardType,h] at hit
    rw [no] at pass
    change walk (fun x => some (x,[])) _ _ = _ at pass
    rw [walk_identity _ _ view.room] at pass
    obtain ⟨unchanged,empty⟩ := Prod.mk.inj (Option.some.inj pass.symm)
    simp [Performs,Shape.plan,Plan.run,Plan.runBy,hit,guard,Storage.dispose,unchanged,empty,Payload.cleared,Storage.released,Storage.snapshot]
    rfl

theorem Represents.performs (rep : Represents shape x val) : Performs shape x := by
  induction rep with
  | word | owner => rfl
  | product xs _ ih => simpa [Performs,Shape.plan,cleared] using fields xs ih []
  | @array elem xs same _ ih =>
    have all : ∀ e ∈ xs, Performs elem e.item := fun e hit => (same e hit) ▸ ih e hit
    simpa [Performs,Shape.plan,cleared] using ViveProofs.ABI.Resources.array (elements xs all)
  | tagged before after_ xs _ _ ih =>
    let members := Payloads.ofList (xs.map Entry.item)
    let row := Shape.product (.ofList (xs.map Entry.ty))
    have passed : row.plan.run (.aggregate members) = some (.aggregate members.cleared,join members.traces) := by
      change Performs row (Payload.pack (xs.map Entry.item))
      simpa [Performs,row,Shape.plan,cleared] using fields xs ih []
    simpa [Performs,Shape.plan,Payload.cleared,Payload.trace,row,members] using branch before after_ row 0 0 passed
  | store d data xs v view _ same _ ih =>
    exact stored d _ _ data view (fun x hit => (same x hit) ▸ ih x hit)

end ViveProofs.ABI.Resources
