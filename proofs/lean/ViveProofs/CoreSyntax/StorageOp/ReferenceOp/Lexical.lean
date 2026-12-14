-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Signature
import ViveProofs.CoreSyntax.StorageOp.ReferenceOp.Meaning

/-! Each key in a selected path has a declared field name
    or the exact spelling of a supported storage measure. -/
namespace ViveProofs.CoreSyntax.StorageOp.ReferenceOp
open Vive.Core.FieldProjection (path?)

private theorem dotted (parsed : path? name false = some (root,rest)) : Path name := by
  simp only [path?,bind,Option.bind_eq_some] at parsed
  obtain ⟨_,_,parsed⟩ := parsed
  split at parsed
  · rename_i base first tail parts
    simp [guard,Option.bind_eq_some] at parsed
    refine ⟨by simp [parts],?_,?_⟩
    · rw [parts]
      exact (Grammar.Lexical.operandRoot_iff base).mp parsed.1
    · intro n mem
      simp only [parts,List.tail_cons,List.mem_cons] at mem
      apply (Grammar.Lexical.name_iff n true).mp
      rcases mem with rfl | mem
      · exact parsed.2.1.1
      · exact parsed.2.1.2 n mem
  · contradiction

private theorem Place.authored {n : String} (p : Place n) : ¬Vive.Identifier.privateName n := by
  intro marked
  have front : n.front == '#' := (Bool.and_eq_true_iff.mp marked).1
  obtain ⟨xs,start⟩ := List.head?_eq_some_iff.mp ((Text.front_iff n '#' (by decide)).mp front)
  have bad : ¬Grammar.Lexical.Subsequent '#' true := by
    unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial
    decide
  rcases p with name | path
  · exact name.excludes bad (by decide) (by rw [start]; simp)
  obtain ⟨parts,split,length,root,_⟩ := path_iff.mp path
  cases parts with
  | nil => simp at length
  | cons k ks =>
    have part : k = String.mk (n.toList.takeWhile (· != '.')) := split.initial
    change OperandName k at root
    exact root.excludes bad (by decide) (by rw [part,start]; simp)

private theorem projected (name : Named s b)
    (src : SystemOp.Place s (s.projection b keys).1 i) :
    Place b ∧ keys ⊆ (s.projection b keys).2 := by
  revert src
  simp only [Vive.Core.Check.OperandScope.projection]
  split
  · rename_i quoted
    exact fun src => (Place.authored (name.place src) (Bool.and_eq_true_iff.mp quoted).1).elim
  split
  · exact fun src => ⟨name.place src,by simp⟩
  split
  · rename_i root path parsed
    split
    · exact fun _ => ⟨.inr (dotted parsed),fun _ m => List.mem_append_right _ m⟩
    · exact fun src => ⟨name.place src,by simp⟩
  · exact fun src => ⟨name.place src,by simp⟩

private theorem borrow (names : NamesOn s ("borrow.place"::a::b::keys)) (fields : FieldsNamed rs) (h : Borrow rs s a b keys op) :
    Operands [referenceOps] "borrow.place" (a::b::keys) := by
  obtain ⟨_,_,_,_,src,route,dst,_⟩ := h
  obtain ⟨place,sub⟩ := projected (names.get b) src
  exact ⟨(names.get _).place dst,.inl place,fun n m => Fields.Route.names fields route n (sub m)⟩

private theorem read (names : NamesOn s ("read.place"::a::b::keys)) (fields : FieldsNamed rs) (h : Read rs s a b keys op) :
    Operands [referenceOps] "read.place" (a::b::keys) := by
  obtain ⟨i,src,read⟩ := h
  obtain ⟨place,sub⟩ := projected (names.get b) src
  suffices h : Place a ∧ ∀ n ∈ (s.projection b keys).2, Header.Name n from
    ⟨h.1,place,fun n m => h.2 n (sub m)⟩
  generalize (s.projection b keys).2 = path at read ⊢
  rcases read with q|stride|tag|copy
  · obtain ⟨key,_,rfl,measure,_,dst,_⟩ := q
    have name : ∀ n ∈ [key], Header.Name n := by simpa using measure.keyName
    exact ⟨(names.get _).typed dst,name⟩
  · obtain ⟨rfl,_,_,_,_,dst,_⟩ := stride
    refine ⟨(names.get _).typed dst,?_⟩
    change ∀ n ∈ ["stride"], Header.Name n
    simp only [List.mem_singleton,forall_eq]
    unfold Header.Name Grammar.Lexical.Name Grammar.Lexical.Subsequent Grammar.Lexical.Initial
    dsimp; decide
  · obtain ⟨rfl,_,_,_,dst,_⟩ := tag
    refine ⟨(names.get _).typed dst,?_⟩
    change ∀ n ∈ ["tag"], Header.Name n
    simp only [List.mem_singleton,forall_eq]
    unfold Header.Name Grammar.Lexical.Name Grammar.Lexical.Subsequent Grammar.Lexical.Initial
    dsimp; decide
  · obtain ⟨_,_,route,_,_,dst,_⟩ := copy
    exact ⟨(names.get _).typed dst,Fields.Route.names fields route⟩

theorem lexical_on (names : NamesOn s ws) (fields : FieldsNamed rs) : Meaning rs s ws op → Form ws := by
  form_cases Meaning in referenceOps on ws as h
  all_goals first | exact read names fields h | exact borrow names fields h | skip
  all_goals simp only [Field,Value,Move,LocalRef,Cell,Buffer.transfer_iff,Args.one,Args.two,Args.three] at h
  all_goals repeat' rcases h with ⟨_,h⟩
  all_goals lexical_operands names
  all_goals apply Fields.declared_name fields <;> assumption

theorem lexical (names : Names s) (fields : FieldsNamed rs) : Meaning rs s ws op → Form ws :=
  lexical_on (names.on _) fields

end ViveProofs.CoreSyntax.StorageOp.ReferenceOp
