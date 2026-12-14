-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Signature
import ViveProofs.CoreSyntax.StorageOp.Bytes.Meaning

/-! The byte grammar admits the exact window shapes of
    the compiler and the entire literal list of an owner. -/
namespace ViveProofs.CoreSyntax.StorageOp.Bytes

private theorem named (names : Named s n) (h : View s n i) : Place n := names _ h.1

private theorem editable (names : Named s n) (h : Editable s n i) : Place n := names _ h.1

private theorem span (names : Named s n) (h : SpanSource s n i) : Place n := names _ h.1

private theorem layout (h : LayoutName n l) : Layout n := ⟨l,h⟩

private theorem each (names : NamesOn s vs) (h : Types.Each (SystemOp.Word s) vs xs) : ∀ v ∈ vs, Word v := by
  induction h with
  | nil => simp
  | cons w _ ih => exact List.forall_mem_cons.mpr ⟨(names.get _).word w,ih names.tail⟩

private theorem window (names : NamesOn s ("bytes.window"::a::b::start::count::args)) (h : Window s a b start count args op) :
    Operands [byteOps] "bytes.window" (a::b::start::count::args) := by
  obtain ⟨_,_,target,parent,_,_,shape,_,_,lo,n,_⟩ := h
  rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_,_⟩⟩⟩⟩ <;> try contradiction
  · exact ⟨named (names.get _) target,.inl (named (names.get _) parent),(names.get _).word lo,(names.get _).word n,rfl⟩
  · obtain ⟨_,_,_,pitch,rows,index,_⟩ := shape
    exact ⟨named (names.get _) target,.inl (named (names.get _) parent),(names.get _).word lo,(names.get _).word n,(names.get _).word pitch,
      (names.get _).word rows,(names.get _).word index,rfl⟩

theorem lexical_on (names : NamesOn s ws) : Meaning s ws op → Form ws := by
  form_cases Meaning in byteOps on ws as h
  all_goals try exact window names h
  all_goals simp only [Args.two,Args.three,Args.four,Span] at h
  all_goals repeat' rcases h with ⟨_,h⟩
  all_goals lexical_operands names
  all_goals first
    | (apply named <;> assumption)
    | (left; apply named <;> assumption)
    | (apply editable <;> assumption)
    | (apply span <;> assumption)
    | (apply layout <;> assumption)
    | (apply each <;> assumption)

theorem lexical (names : Names s) : Meaning s ws op → Form ws :=
  lexical_on (names.on _)

end ViveProofs.CoreSyntax.StorageOp.Bytes
