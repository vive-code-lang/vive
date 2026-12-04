-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Inline
import ViveProofs.CoreSyntax.StorageOp.Bytes.Meaning

/-! The byte grammar admits the exact window shapes of
    the compiler and the entire literal list of an owner. -/
namespace ViveProofs.CoreSyntax.StorageOp.Bytes

private theorem named (names : Names s) (h : View s n i) : Place n := names _ _ h.1

private theorem span (names : Names s) (h : SpanSource s n i) : Place n := names _ _ h.1

private theorem layout (h : LayoutName n l) : Layout n := ⟨l,h⟩

private theorem each (names : Names s) (h : Types.Each (SystemOp.Word s) vs xs) : ∀ v ∈ vs, Word v := by
  induction h with
  | nil => simp
  | cons w _ ih => exact List.forall_mem_cons.mpr ⟨names.word w,ih⟩

private theorem window (names : Names s) (h : Window s a b start count args op) :
    Operands "bytes.window" (a::b::start::count::args) := by
  obtain ⟨_,_,target,parent,_,_,shape,_,_,lo,n,_⟩ := h
  rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_,_⟩⟩⟩⟩ <;> try contradiction
  · exact ⟨named names target,named names parent,names.word lo,names.word n,rfl⟩
  · obtain ⟨_,_,_,pitch,rows,index,_⟩ := shape
    exact ⟨named names target,named names parent,names.word lo,names.word n,names.word pitch,
      names.word rows,names.word index,rfl⟩

theorem lexical (names : Names s) : Meaning s ws op → Form ws := by
  form_cases Meaning via Meaning.match_1 on ws as h
  all_goals try exact window names h
  all_goals simp only [Args.two,Args.three,Args.four,Span] at h
  all_goals repeat' rcases h with ⟨_,h⟩
  all_goals repeat' apply And.intro
  all_goals try rfl
  all_goals solve_by_elim [names.typed,names.word,named names,span names,layout,each names]

end ViveProofs.CoreSyntax.StorageOp.Bytes
