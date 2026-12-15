-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Layouts.Inference.Signature

/-! Host types and their fields are grounded in physical host
    declarations. A field binding has exactly one colon and a
    host-qualified path. -/
namespace ViveProofs.CoreSyntax.Layouts.Index
open Vive.Frontend.Layouts
open Vive.Source (Declaration Module)

def Host (ms : List Module) (name : String) :=
  ∃ m ∈ ms, ∃ d ∈ m.declarations.toList, ∃ fs, d.words = "host"::name::fs

theorem host_iff : (catalog ms).hostNames.contains name ↔ Host ms name := by
  have one (d : Declaration) (file) : (name,()) ∈ hosts file d ↔ ∃ fs, d.words = "host"::name::fs := by
    unfold hosts
    generalize d.words = ws
    split <;> simp_all [eq_comm]
  simp only [hostNames,contributed,one,Host]

private theorem member_iff : hostField? host w = some (key,ty) ↔
    ∃ member, Split w member ty ∧ key = host ++ "." ++ member := by
  unfold hostField?
  constructor
  · intro used
    split at used
    · rename_i member t found
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj used)
      exact ⟨member,Text.Delimited.two.mp (Header.slotField_iff.mp found),rfl⟩
    · cases used
  · rintro ⟨member,form,rfl⟩
    have parts := (Header.slotField_iff (kind := some ty)).mpr (Text.Delimited.two.mpr form)
    simp [parts]

def Member (ms : List Module) (key ty : String) :=
  ∃ m ∈ ms, ∃ d ∈ m.declarations.toList, ∃ name fs, d.words = "host"::name::fs ∧
    ∃ f ∈ fs, ∃ member, Split f member ty ∧ key = name ++ "." ++ member

theorem member_binding : (key,ty) ∈ bindings ms fields ↔ Member ms key ty := by
  have one (d : Declaration) (file) : (key,ty) ∈ fields file d ↔
      ∃ name fs, d.words = "host"::name::fs ∧ ∃ f ∈ fs, ∃ member, Split f member ty ∧ key = name ++ "." ++ member := by
    unfold fields
    generalize d.words = ws
    split <;> simp_all [List.mem_filterMap,member_iff,and_assoc]
  simp only [contributed,one,Member]

theorem member_origin (hit : (catalog ms).hostFields[key]? = some ty) : Member ms key ty :=
  member_binding.mp (latest_mem ((hostFields ..).symm.trans hit))

end ViveProofs.CoreSyntax.Layouts.Index

