-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Types.Declaration

/-! A method reference is a physical identifier or a regular
    storage-type application with canonicalized argument spellings. -/
namespace ViveProofs.CoreSyntax.Types
open Vive.Core (TypeExpr nameArg)
open Header (Name bind_iff)

inductive NameArgs : String → String → List String → Prop
  | atom (valid : Name s) : NameArgs s s []
  | app (compound : ¬Name s) (args : Form s (.app n ts)) : NameArgs s n (ts.map TypeExpr.render)

theorem nameArgs_iff : nameArg text = .ok (name,ws) ↔ NameArgs text name ws := by
  have id : Vive.Identifier.valid text true ↔ Name text := Grammar.Lexical.name_iff text true
  constructor
  · intro h
    by_cases valid : Name text
    · simp [nameArg,id.mpr valid,pure,Except.pure] at h
      obtain ⟨rfl,rfl⟩ := h
      exact .atom valid
    · simp only [nameArg,id,valid,↓reduceIte,pure_bind] at h
      obtain ⟨expr,read,last⟩ := bind_iff.mp h
      cases expr <;> cases last
      exact .app valid (read_iff.mp read)
  · intro h
    cases h with
    | atom valid => simp [nameArg,id.mpr valid]; rfl
    | app no form => simp [nameArg,id,no,read_iff.mpr form,bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.Types
