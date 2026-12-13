-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Names
import ViveProofs.CoreSyntax.Header.Symbols
import ViveProofs.CoreSyntax.StorageOp.Scope

/-! Selection of the first declaration with a matching name. The
    prefix records priority when a graph has several candidates. -/
namespace ViveProofs.CoreSyntax.StorageOp
open Vive.Core (findDecl? Record)

def First (xs : List α) (key : α → String) (name : String) (value : α) :=
  key value = name ∧ ∃ before after, xs = before ++ value::after ∧ ∀ v ∈ before, key v ≠ name

theorem first_iff (xs : List α) (key : α → String) :
    xs.find? (fun x => key x == name) = some v ↔ First xs key name v := by
  rw [List.find?_eq_some_iff_append]
  simp [First]

theorem record_iff (rs : List Record) : findDecl? rs Record.name n = some r ↔ First rs Record.name n r := by
  rw [Vive.Core.findDecl?_eq,first_iff]

theorem First.member (h : First xs key name value) : value ∈ xs := by
  obtain ⟨_,_,_,rfl,_⟩ := h
  simp

def FieldsNamed (rs : List Record) :=
  ∀ r ∈ rs, r.cases = [] → ∀ f ∈ r.fields, Header.Name f.name

structure NominalNames (rs : List Record) : Prop where
  fields : FieldsNamed rs
  name : ∀ r ∈ rs, Header.Symbol r.name
  cases : ∀ r ∈ rs, ∀ arm ∈ r.cases, Header.Name arm.1
  host : ∀ r ∈ rs, r.isHostView → r.cases = []

private theorem contains {xs : List α} {k : Nat} (h : (v,i) ∈ xs.zipIdx k) : v ∈ xs := by
  induction xs generalizing k with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with same | rest
    · exact List.mem_cons.mpr (.inl (Prod.mk.inj same).1)
    · exact List.mem_cons_of_mem x (ih rest)

theorem FieldsNamed.selected (h : FieldsNamed rs) (r : Record) (included : r ∈ rs) (plain : r.cases = [])
    (selected : (f,i) ∈ (r.fieldsAt args).zipIdx) : Header.Name f.name := by
  obtain ⟨old,member,rfl⟩ := List.mem_map.mp (contains selected)
  exact h r included plain old member

end ViveProofs.CoreSyntax.StorageOp
