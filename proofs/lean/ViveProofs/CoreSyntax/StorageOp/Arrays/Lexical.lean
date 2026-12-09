-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Inline
import ViveProofs.CoreSyntax.StorageOp.Arrays.Meaning

/-! The variadic projection suffix consists of actual
    declared member names in order. -/
namespace ViveProofs.CoreSyntax.StorageOp.Arrays

private theorem dest (names : Named s n) (h : Item s n t i j x out) : Place n := by
  unfold Item at h
  split at h
  · exact names.typed h.1
  · exact names.ref h.1

private theorem array (names : Named s n) (h : ArraySource s n i k t) : Place n := names _ h.1

private theorem projection (names : NamesOn s ("view.project"::a::b::idx::path)) (fields : FieldsNamed rs) (h : Project rs s a b idx path op) :
    Operands "view.project" (a::b::idx::path) := by
  obtain ⟨_,_,_,_,_,_,_,_,base,out,_,labels,index,_⟩ := h
  exact ⟨(names.get _).loan out,(names.get _).typed base,(names.get _).word index,Object.Selection.names fields labels⟩

private theorem table (names : NamesOn s ("slice.table"::dst::home::rows)) (h : Table s dst home rows op) :
    Operands "slice.table" (dst::home::rows) := by
  obtain ⟨_,_,_,out,slot,_,_,inputs,_⟩ := h
  refine ⟨(names.get _).typed out,(names.get _).typed slot,?_⟩
  intro row mem
  obtain ⟨_,_,ty⟩ := inputs.left mem
  exact (names.tail.tail.tail.get _ mem).typed ty

theorem lexical_on (names : NamesOn s ws) (fields : FieldsNamed rs) : Meaning rs s ws op → Form ws := by
  form_cases Meaning via Meaning.match_1 on ws as h
  all_goals try exact projection names fields h
  all_goals try exact table names h
  all_goals simp only [Prefix,Opening,Length,Read,Write,Fill,Get,Exchange,ArrayLength,SliceGet,SliceEqual,SliceLength,SliceOpen,Find,
    Args.one,Args.two,Args.three] at h
  all_goals repeat' rcases h with ⟨_,h⟩
  all_goals expose_names names
  all_goals repeat' apply And.intro
  all_goals try rfl
  all_goals first | named_operand | (apply dest <;> assumption) | (apply array <;> assumption)

theorem lexical (names : Names s) (fields : FieldsNamed rs) : Meaning rs s ws op → Form ws :=
  lexical_on (names.on _) fields

end ViveProofs.CoreSyntax.StorageOp.Arrays
