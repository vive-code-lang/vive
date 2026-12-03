-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.FrameSyntax
import ViveProofs.CoreSyntax.Frame.Field
import ViveProofs.CoreSyntax.Header.Distinct
import ViveProofs.CoreSyntax.Layouts.Order

/-! A frame starts with a nonempty ordered list of distinct
    physical fields. Its name and every field are identifiers. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (Frame declare)
open Vive.SourceSlots (Field parse identifier)
open Header (Name identifier_iff bind_iff)
open Layouts (Matches)

def names (f : Frame) := f.fields.map Field.name

def Start (origin name : String) (tokens : List String) (f : Frame) :=
  ∃ fields, Matches Spells tokens fields ∧ fields ≠ [] ∧ (fields.map Field.name).Nodup ∧ Name name ∧
    f = {origin,name,fields}

theorem fields_iff : (tokens : List String).mapM parse = .ok fields ↔ Matches Spells tokens fields := by
  constructor
  · intro h; exact Matches.mapM (fun _ _ h => parse_iff.mp h) h
  · intro h
    induction h with
    | nil => rfl
    | cons item _ ih => simp [List.mapM_cons,parse_iff.mpr item,ih,pure,Except.pure,bind,Except.bind]

private theorem shape (origin name : String) (tokens : List String) :
    declare origin name tokens = .ok f ↔
      ∃ fields, tokens.mapM parse = .ok fields ∧ fields ≠ [] ∧ Vive.allDistinct (fields.map Field.name) ∧
        ∃ n, identifier name = .ok n ∧ f = {origin,name := n,fields} := by
  unfold declare
  rw [bind_iff]
  apply exists_congr
  intro fields
  cases empty : fields.isEmpty <;> cases distinct : Vive.allDistinct (fields.map Field.name) <;>
    simp_all [bind_iff,pure,Except.pure]
  intro _; constructor <;> rintro ⟨n,ok,eq⟩ <;> exact ⟨n,ok,eq.symm⟩

theorem declare_iff : declare origin name tokens = .ok f ↔ Start origin name tokens f := by
  simp [shape,fields_iff,allDistinct_iff,identifier_iff,Start,and_assoc]

theorem Start.identifiers (h : Start origin name tokens f) : ∀ x ∈ f.fields, Name x.name := by
  obtain ⟨fields,valid,_,_,_,rfl⟩ := h
  intro x m
  obtain ⟨_,_,spelt⟩ := valid.member m
  exact spelt.1

end ViveProofs.CoreSyntax.Schemas

