-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Inline
import ViveProofs.CoreSyntax.StorageOp.ReferenceOp.Meaning

/-! Each key in a selected path has a declared field name
    or the exact spelling of a supported storage measure. -/
namespace ViveProofs.CoreSyntax.StorageOp.ReferenceOp

private theorem borrow (names : NamesOn s ("borrow.place"::a::b::keys)) (fields : FieldsNamed rs) (h : Borrow rs s a b keys op) :
    Operands "borrow.place" (a::b::keys) := by
  obtain ⟨_,_,_,src,route,_,dst,_⟩ := h
  exact ⟨(names.get _).ref dst,(names.get _).place src,Fields.Route.names fields route⟩

private theorem read (names : NamesOn s ("read.place"::a::b::keys)) (fields : FieldsNamed rs) (h : Read rs s a b keys op) :
    Operands "read.place" (a::b::keys) := by
  obtain ⟨i,src,q|stride|tag|copy⟩ := h
  · obtain ⟨key,_,rfl,measure,_,dst,_⟩ := q
    have name : ∀ n ∈ [key], Header.Name n := by simpa using measure.keyName
    exact ⟨(names.get _).typed dst,(names.get _).place src,name⟩
  · obtain ⟨rfl,_,_,_,_,_,_,_,dst,_⟩ := stride
    refine ⟨(names.get _).typed dst,(names.get _).place src,?_⟩
    change ∀ n ∈ ["stride"], Header.Name n
    simp only [List.mem_singleton,forall_eq]
    unfold Header.Name Grammar.Lexical.Name Grammar.Lexical.Subsequent Grammar.Lexical.Initial
    dsimp; decide
  · obtain ⟨rfl,_,_,_,dst,_⟩ := tag
    refine ⟨(names.get _).typed dst,(names.get _).place src,?_⟩
    change ∀ n ∈ ["tag"], Header.Name n
    simp only [List.mem_singleton,forall_eq]
    unfold Header.Name Grammar.Lexical.Name Grammar.Lexical.Subsequent Grammar.Lexical.Initial
    dsimp; decide
  · obtain ⟨_,_,route,_,_,dst,_⟩ := copy
    exact ⟨(names.get _).typed dst,(names.get _).place src,Fields.Route.names fields route⟩

theorem lexical_on (names : NamesOn s ws) (fields : FieldsNamed rs) : Meaning rs s ws op → Form ws := by
  form_cases Meaning via Meaning.match_1 on ws as h
  all_goals first | exact read names fields h | exact borrow names fields h | skip
  all_goals simp only [Field,Value,Move,LocalRef,Cell,Buffer.transfer_iff,Args.one,Args.two,Args.three] at h
  all_goals repeat' rcases h with ⟨_,h⟩
  all_goals repeat' apply And.intro
  all_goals try rfl
  all_goals expose_names names
  all_goals solve_by_elim [Named.typed,Named.ref,Named.word,Named.place,Fields.declared_name fields]

theorem lexical (names : Names s) (fields : FieldsNamed rs) : Meaning rs s ws op → Form ws :=
  lexical_on (names.on _) fields

end ViveProofs.CoreSyntax.StorageOp.ReferenceOp
