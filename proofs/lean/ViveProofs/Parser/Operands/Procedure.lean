-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Operands.Calls

/-! Physical procedure names and their placement hints. -/
namespace ViveProofs.Parser.Operands
open Vive.Surface

/-- A procedure may itself be named cold, with optional type arguments.
    Its placement hint is the separate token after its name. -/
inductive Header (word : Relation String) : Relation String
  | ordinary (plain : (token s).text ≠ "cold") (read : word s name t) : Header word s name t
  | cold (label : (token s).text = "cold") (plain : (token (advance s)).text ≠ "<") :
      Header word s "cold" (advance s)
  | generic (label : (token s).text = "cold") (args : (token (advance s)).text = "<")
      (read : word (advance s) suffix t) : Header word s ("cold" ++ suffix) t

def Placement (u : Cursor) (cold : Bool) (t : Cursor) :=
  (((token u).text = "cold" ∧ (token u).lexical) ∧ cold = true ∧ advance u = t) ∨
  ((token u).text ≠ "cold" ∧ cold = false ∧ u = t)

private theorem placement (u : Cursor) :
    Reads (acceptKeyword "cold") u cold t ↔ Placement u cold t := by
  cases cold <;> simp [Placement,and_assoc]

private theorem hint (n : String) :
    Reads (acceptKeyword "cold" >>= fun flag => pure (n,flag)) s (name,cold) t ↔ n = name ∧ Placement s cold t := by
  rw [reads_bind]
  simp only [reads_pure, Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,h,⟨rfl,rfl⟩,rfl⟩
    exact ⟨rfl,(placement _).mp h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨_,_,(placement _).mpr h,⟨rfl,rfl⟩,rfl⟩

def NamedProcedure (s : Cursor) (name : String) (cold : Bool) (t : Cursor) :=
  ∃ u, Header (TypeOperand ["cold","("]) s name u ∧ Placement u cold t

theorem procedure_segment_iff :
    Reads Frame.procedureName s (name,cold) t ↔
      NamedProcedure s name cold t := by
  unfold Frame.procedureName NamedProcedure
  rw [accept_bind]
  simp only [Bool.false_eq_true, if_false, if_true, pure_bind, reads_bind (Frame.namedWord _), reads_bind peek,
    hint, reads_ite, reads_peek, beq_iff_eq, and_assoc, exists_and_left, exists_eq_left']
  constructor
  · rintro (⟨label,(⟨args,n,u,read,rfl,hint⟩ | ⟨plain,rfl,hint⟩)⟩ | ⟨plain,n,u,read,rfl,hint⟩)
    · exact ⟨u,.generic label args (typeOperand_iff.mp read),hint⟩
    · exact ⟨_,.cold label plain,hint⟩
    · exact ⟨u,.ordinary plain (typeOperand_iff.mp read),hint⟩
  · rintro ⟨u,h,place⟩
    cases h with
    | ordinary plain word => exact .inr ⟨plain,_,_,typeOperand_iff.mpr word,rfl,place⟩
    | cold label plain => exact .inl ⟨label,.inr ⟨plain,rfl,place⟩⟩
    | generic label args word => exact .inl ⟨label,.inl ⟨args,_,_,typeOperand_iff.mpr word,rfl,place⟩⟩

def TypeWord (stops : List String) (s : Cursor) (name : String) (t : Cursor) :=
  Word stops s name t ∧ WholeWords t.tokens s.pos t.pos ∧ Vive.Surface.Parser.typeHyphen? s t.pos name = none

private theorem header_word (ended : Ended (input s)) :
    Header (TypeOperand ["cold","("]) s name t ↔ Header (TypeWord ["cold","("]) s name t := by
  constructor
  · intro h
    cases h with
    | ordinary k w => exact .ordinary k ⟨(operand_word ended).mp w.1,w.2⟩
    | cold k p => exact .cold k p
    | generic k a w => exact .generic k a ⟨(operand_word (ended.step (by simp [k]))).mp w.1,w.2⟩
  · intro h
    cases h with
    | ordinary k w => exact .ordinary k ⟨operand_iff.mp w.1.reads,w.2⟩
    | cold k p => exact .cold k p
    | generic k a w => exact .generic k a ⟨operand_iff.mp w.1.reads,w.2⟩

theorem procedure_name_iff (ended : Ended (input s)) :
    Reads Frame.procedureName s (name,cold) t ↔
      ∃ u, Header (TypeWord ["cold","("]) s name u ∧ Placement u cold t := by
  simp only [procedure_segment_iff,NamedProcedure,header_word ended]

theorem NamedProcedure.span (h : NamedProcedure s name cold t) : Span s t := by
  obtain ⟨u,read,hint⟩ := h
  have head : Span s u := by
    cases read with
    | ordinary _ w => exact w.span
    | cold => exact .advance
    | generic _ _ w => exact Span.advance.trans w.span
  rcases hint with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
  · exact head.trans .advance
  · exact head

end ViveProofs.Parser.Operands
