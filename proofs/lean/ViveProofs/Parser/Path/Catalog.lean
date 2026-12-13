-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Path
import ViveProofs.Grammar.Identifier

/-! A catalog selection preserves the site of its root and resolves each
    member independently of any places available to the caller. -/
namespace ViveProofs.Parser
open Vive.Surface
open scoped Pass.Recursion

def CatalogLabel (s : Cursor) := Grammar.Lexical.Name (token s).operandName.unquoted.text true

theorem memberName_iff : Reads (Parser.memberName kind) s n t ↔
    CatalogLabel s ∧ (token s).operandName.unquoted = n ∧ advance s = t := by
  simp [Parser.memberName,CatalogLabel,Grammar.Lexical.name_iff,reads_ite,and_assoc]

/-- Recover the underlying token to use the common dotted-field theorem. -/
private def rawMember : Parse Token := do
  let t ← peek
  let _ ← Parser.memberName
  return t

private theorem raw : ReaderOf rawMember (fun s _ => CatalogLabel s) := by
  intro s n t
  simp [rawMember,memberName_iff,and_assoc,and_comm,and_left_comm]

private theorem decoded : Parser.memberName = (do return (← rawMember).operandName.unquoted) := by
  funext s
  simp only [rawMember,bind,EStateM.bind,peek_eq]
  cases read : Parser.memberName "a catalog" s with
  | error => rfl
  | ok x t => rw [←(memberName_iff.mp read).2.1]; rfl

private def qualify (s : String) (t : Token) := s ++ "." ++ t.operandName.unquoted.text

private theorem qualifiedFields : Reads (dottedFields Parser.memberName name) s value t ↔
    ∃ xs, Links (fun s _ => CatalogLabel s) s xs t ∧ xs.foldl qualify name = value := by
  have eq : dottedFields Parser.memberName name = Pass.Recursion.loop (fieldStep rawMember qualify) name := by
    rw [decoded]
    unfold dottedFields fieldStep qualify
    simp only [bind_assoc,pure_bind,bind_pure]
    rfl
  rw [eq, fieldLoop_iff raw]

def CatalogPath (s : Cursor) (key : Token) (t : Cursor) :=
  CatalogLabel s ∧ ∃ xs, Links (fun s _ => CatalogLabel s) (advance s) xs t ∧
    key = {(token s).operandName.unquoted with text := xs.foldl qualify (token s).operandName.unquoted.text}

theorem CatalogPath.site (h : CatalogPath s key t) : key.toSite = (token s).toSite := by
  obtain ⟨_,_,_,rfl⟩ := h
  have site : (token s).operandName.toSite = (token s).toSite := by
    cases e : (token s).privateSpelling? (token s).text <;>
      simp only [Token.operandName,e] <;> split <;> rfl
  unfold Token.unquoted
  split <;> exact site

theorem CatalogPath.span (h : CatalogPath s key t) : Span s t ∧ s.pos < t.pos := by
  obtain ⟨_, _, fields, _⟩ := h
  have moved := fields.span
  refine ⟨Span.advance.trans moved,?_⟩
  exact Nat.lt_of_succ_le moved.2

theorem catalogReference_iff : Reads catalogReference s n t ↔ CatalogPath s n t := by
  simp only [catalogReference,reads_bind,memberName_iff,qualifiedFields,reads_pure]
  constructor
  · rintro ⟨_,_,⟨named,rfl,rfl⟩,_,_,⟨xs,fields,rfl⟩,rfl,rfl⟩
    exact ⟨named,xs,fields,rfl⟩
  · rintro ⟨named,xs,fields,rfl⟩
    exact ⟨_,_,⟨named,rfl,rfl⟩,_,_,⟨xs,fields,rfl⟩,rfl,rfl⟩

end ViveProofs.Parser
