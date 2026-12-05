-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Decode.Direct
import ViveProofs.CoreSyntax.Decode.Layout
import ViveProofs.CoreSyntax.Call.Invocation

/-! Decode a physical operation and its continuation. A supplied
    literal table has its own indexed lookup form. Other operations
    delegate operand resolution to the ordinary checked decoder. -/
namespace ViveProofs.CoreSyntax.Decode
open Vive.Core
open Check (resolveLine resolveTypedOp OperandScope Continuation)

def operand (w : String) := w != "->" && w != "else"

def Primitive (p : Program) (scope : OperandScope) (words : List String) (op : Op) (types : Option (List Ty)) : Option WordTable → Prop
  | none => resolveTypedOp p scope words types = .ok op
  | some table => ∃ index slot, words = ["table.lookup",index] ∧ table.check = .ok () ∧
      scope.typed index .word = .ok slot ∧ op = .lookup slot table

def TextStep (p : Program) (scope : OperandScope) (labels : Labels) (size pc : Nat) (line : Line) (ins : Instr) :=
  ∃ words op edge, Cut operand line.words words edge.words ∧ Primitive p scope words op line.resolvedCall line.literalTable ∧
    Connected labels size pc op edge ins

private theorem parsed (plain : ¬Direct line.words) (src : line.words.span operand = (words,suffix)) :
    resolveLine p scope labels size pc line none = .ok ins ↔ ∃ op edge, Primitive p scope words op line.resolvedCall line.literalTable ∧
      Continuation.parse suffix = .ok edge ∧ resolveLine p scope labels size pc line (some (op,edge)) = .ok ins := by
  simp only [resolveLine,bind_pure,pure_bind]
  unfold operand at src
  split
  · rename_i e
    rw [e] at plain
    exact (plain ⟨_,.ok⟩).elim
  · rename_i e
    rw [e] at plain
    exact (plain ⟨_,.err⟩).elim
  · rename_i e
    rw [e] at plain
    exact (plain ⟨_,.fault⟩).elim
  · rename_i e
    rw [e] at plain
    exact (plain ⟨.step .choice 0 0,.branch trivial trivial⟩).elim
  · rename_i e
    rw [e] at plain
    exact (plain ⟨.jump 0,.jump trivial⟩).elim
  · rw [src]
    cases line.literalTable with
    | none => simp [Primitive, Header.bind_iff]
    | some table =>
      simp only [Primitive,Header.bind_iff]
      split <;> simp_all [Header.bind_iff,pure,Except.pure,throw,and_assoc]
      have ok : (∃ x, table.check = .ok x) ↔ table.check = .ok () :=
        ⟨fun ⟨_,h⟩ => h, fun h => ⟨(),h⟩⟩
      rw [ok]
      constructor
      · rintro ⟨table_,slot,hit,next⟩
        exact ⟨table_,_,⟨slot,hit,rfl⟩,next⟩
      · rintro ⟨table_,_,⟨slot,hit,rfl⟩,next⟩
        exact ⟨table_,slot,hit,next⟩

theorem text_iff (plain : ¬Direct line.words) :
    resolveLine p scope labels size pc line none = .ok ins ↔ TextStep p scope labels size pc line ins := by
  constructor
  · intro h
    cases cut : line.words.span operand with
    | mk words suffix =>
      obtain ⟨_,_,prim,edge,run⟩ := (parsed plain cut).mp h
      rw [Call.continuation_iff.mp edge] at cut
      exact ⟨_,_,_,cut_iff.mp cut,prim,prepared_iff.mp run⟩
  · rintro ⟨_,_,_,cut,prim,edge⟩
    exact (parsed plain cut.read).mpr ⟨_,_,prim,Call.continuation_iff.mpr rfl,prepared_iff.mpr edge⟩

theorem operand_iff (plain : ¬Direct line.words) (split : Cut operand line.words words edge.words) :
    resolveLine p scope labels size pc line none = .ok ins ↔
      ∃ op, Primitive p scope words op line.resolvedCall line.literalTable ∧ Connected labels size pc op edge ins := by
  rw [parsed plain split.read]
  have suffix : Continuation.parse edge.words = .ok edge := Call.continuation_iff.mpr rfl
  simp [suffix,prepared_iff]

/-- A prepared operation supplies a structured continuation. The raw
    path recognizes direct control forms, then the operation decoder. -/
def Resolution (p : Program) (scope : OperandScope) (labels : Labels) (size pc : Nat) (line : Line)
    (prepared : Option (Op × Continuation)) (ins : Instr) :=
  match prepared with
  | some (op,edge) => Connected labels size pc op edge ins
  | none => Control (Label labels) line.words ins ∨ (¬Direct line.words ∧ TextStep p scope labels size pc line ins)

theorem resolveLine_iff : resolveLine p scope labels size pc line prepared = .ok ins ↔
    Resolution p scope labels size pc line prepared ins := by
  cases prepared with
  | some pair => obtain ⟨_,_⟩ := pair; exact prepared_iff
  | none =>
    by_cases direct : Direct line.words
    · simpa [Resolution,direct] using (direct_iff (ins := ins) direct)
    · have no : ¬Control (Label labels) line.words ins := mt Control.direct direct
      simpa [Resolution,direct,no] using (text_iff (ins := ins) direct)

end ViveProofs.CoreSyntax.Decode
