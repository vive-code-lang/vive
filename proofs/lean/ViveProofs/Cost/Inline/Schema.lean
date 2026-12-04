-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inline.Shapes
import Vive.Core.Check.Names
import Vive.Core.IR.Object

/-! The fields of a record that determine its inline dependencies and
    C object shape. Comparing these declarations admits source moves
    and field renames, while preserving field types and their order. -/
namespace ViveProofs.Cost.Inline
open Vive.Core

structure Schema where
  name : String
  params : List String
  fields : List Ty
  vtable : List (String × List (Ty × Bool))
  reprC : Bool
  product : Bool
  alignment : Nat
  deriving DecidableEq

def schema (r : Record) : Schema :=
  ⟨r.name,r.params,r.fields.map Field.ty,r.vtable,r.reprC,r.isCProduct,r.alignment.getD 1⟩

abbrev SameSchema (a b : Record) := schema a = schema b

variable {a b : Record}

theorem SameSchema.name (h : SameSchema a b) : a.name = b.name := congrArg Schema.name h
theorem SameSchema.params (h : SameSchema a b) : a.params = b.params := congrArg Schema.params h
theorem SameSchema.fields (h : SameSchema a b) : a.fields.map Field.ty = b.fields.map Field.ty := congrArg Schema.fields h
theorem SameSchema.vtable (h : SameSchema a b) : a.vtable = b.vtable := congrArg Schema.vtable h
theorem SameSchema.reprC (h : SameSchema a b) : a.reprC = b.reprC := congrArg Schema.reprC h
theorem SameSchema.product (h : SameSchema a b) : a.isCProduct = b.isCProduct := congrArg Schema.product h
theorem SameSchema.alignment (h : SameSchema a b) : a.alignment.getD 1 = b.alignment.getD 1 := congrArg Schema.alignment h

theorem SameSchema.slot (h : SameSchema a b) (use_ : f ∈ b.fields) : ∃ g ∈ a.fields, g.ty = f.ty := by
  have m := List.mem_map_of_mem (f:=Field.ty) use_
  rw [←h.fields] at m
  exact List.mem_map.mp m

private theorem types (r : Record) : (r.fieldsAt ts).map Field.ty =
    (r.fields.map Field.ty).map (·.subst (r.params.zip ts)) := by
  rw [Record.fieldsAt,List.map_map,List.map_map]
  rfl

theorem SameSchema.at_types (h : SameSchema a b) (ts : List Ty) :
    (a.fieldsAt ts).map Field.ty = (b.fieldsAt ts).map Field.ty := by rw [types,types,h.fields,h.params]

theorem scan_types (f : Ty → Result α) (xs : List Field) :
    xs.mapM (fun x => f x.ty) = (xs.map Field.ty).mapM f := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.mapM_cons,ih]

theorem SameSchema.inspect (h : SameSchema a b) (known : Check.Inline.Known) :
    Check.Inline.inspect known a = Check.Inline.inspect known b := by
  unfold Check.Inline.inspect
  rw [scan_types,scan_types,h.fields,h.params]

def Includes (source target : List Record) := source.map schema ⊆ target.map schema

def Embedded (rs : List Record) (r : Record) := ∃ q, findDecl? rs Record.name r.name = some q ∧ SameSchema r q

def Embeds (source target : List Record) := ∀ r ∈ source, Embedded target r

theorem Embeds.of_includes (unique : (target.map Record.name).Nodup) (sub : Includes source target) :
    Embeds source target := by
  intro r m
  obtain ⟨q,hit,eq⟩ := List.mem_map.mp (sub (List.mem_map_of_mem m))
  have h : SameSchema r q := eq.symm
  exact ⟨q,h.name.symm ▸ findDecl?_named unique hit,h⟩

theorem Embeds.self (unique : (rs.map Record.name).Nodup) : Embeds rs rs := .of_includes unique (fun _ m => m)

theorem Embedded.nominal (h : Embedded rs r) (valid : ∀ f ∈ r.fields, Sized rs (f.ty.subst (r.params.zip args))) :
    Sized rs (.named r.name args) := by
  obtain ⟨q,found,same⟩ := h
  apply Inline.nominal found
  intro f m
  obtain ⟨g,mem,ty⟩ := same.slot m
  rw [←same.params,←ty]
  exact valid _ mem

theorem Embedded.header (h : Embedded rs r) (known_ : Sound rs table) (ok : Check.Inline.inspect table r = .ok flags) :
    Header rs r.name flags := by
  obtain ⟨q,found,same⟩ := h
  rw [same.inspect] at ok
  rw [same.name] at found ⊢
  exact inspected_header found known_ ok

end ViveProofs.Cost.Inline
