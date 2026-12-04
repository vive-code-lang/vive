-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Index
import ViveProofs.CoreSyntax.Embedded.Opening

/-! Start an embedded body at the first nontrivial physical row.
    The row and each preceding comment come from the same text. -/
namespace ViveProofs.CoreSyntax.Composition.SurfaceRegion
open Vive.Source (lineTokens)
open Vive.Source.Rows (Row all)

def First (text : String) (r : Row) :=
  lineTokens r.slice ≠ [] ∧ ∃ pre rest, (all text).toList = pre ++ r :: rest ∧ ∀ x ∈ pre, lineTokens x.slice = []

def first? (text : String) := (all text).toList.find? (fun r => !(lineTokens r.slice).isEmpty)

theorem first_iff : first? text = some r ↔ First text r := by
  rw [first?,List.find?_eq_some_iff_append]
  simp [First]

theorem First.authored (h : First text r) : File.Authored text r := by
  obtain ⟨_,xs,ys,eq,_⟩ := h
  have m : r ∈ (all text).toList := by simp [eq]
  obtain ⟨i,p⟩ := List.getElem?_of_mem m
  rw [Array.getElem?_toList] at p
  exact (File.lookup p).2

def opening? : List String → Option (Bool × Option String)
  | ["surface", "{"] => some (false,none)
  | ["surface", "->", name, "{"] => some (false,some name)
  | ["surface", "frame", "{"] => some (true,none)
  | _ => none

theorem opening_iff : opening? ws = some (m,d) ↔ Embedded.Opening ws m d := by
  constructor
  · intro h; unfold opening? at h; split at h <;> cases h <;> constructor
  · intro h; cases h <;> rfl

end ViveProofs.CoreSyntax.Composition.SurfaceRegion
