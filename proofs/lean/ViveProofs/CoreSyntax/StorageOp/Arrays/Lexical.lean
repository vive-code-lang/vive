-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Inline
import ViveProofs.CoreSyntax.StorageOp.Arrays.Meaning

/-! The variadic projection suffix consists of actual
    declared member names in order. -/
namespace ViveProofs.CoreSyntax.StorageOp.Arrays

private theorem dest (names : Names s) (h : Item s n t i j x out) : Place n := by
  unfold Item at h
  split at h
  · exact names.typed h.1
  · exact names.ref h.1

private theorem loan (names : Names s) (h : Loan s n t i) : Place n := names.typed h.1

private theorem source (names : Names s) (h : SystemOp.Place s n i) : Place n := names _ _ h

private theorem array (names : Names s) (h : ArraySource s n i k t) : Place n := names _ _ h.1

private theorem projection (names : Names s) (fields : FieldsNamed rs) (h : Project rs s a b idx path op) :
    Operands "view.project" (a::b::idx::path) := by
  obtain ⟨_,_,_,_,_,_,_,_,base,out,_,labels,index,_⟩ := h
  exact ⟨loan names out,names.typed base,names.word index,Object.Selection.names fields labels⟩

theorem lexical (names : Names s) (fields : FieldsNamed rs) : Meaning rs s ws op → Form ws := by
  form_cases Meaning via Meaning.match_1 on ws as h
  all_goals try exact projection names fields h
  all_goals simp only [Opening,Length,Read,Write,Fill,Get,Exchange,ArrayLength,SliceGet,SliceLength,SliceOpen,Find,
    Args.one,Args.two,Args.three] at h
  all_goals repeat' rcases h with ⟨_,h⟩
  all_goals repeat' apply And.intro
  all_goals try rfl
  all_goals solve_by_elim [names.typed,names.ref,names.owned,names.word,dest names,loan names,source names,array names]

end ViveProofs.CoreSyntax.StorageOp.Arrays
