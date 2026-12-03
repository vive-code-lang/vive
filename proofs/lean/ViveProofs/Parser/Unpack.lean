-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Update

/-! Record bindings require a comma after the first name, including
    the singleton form. Subsequent names may end with a trailing comma. -/
namespace ViveProofs.Parser.Commands
open Vive.Surface
open Pass.Recursion (loop)
open scoped Pass.Recursion

inductive FieldName (xs : Array Token) (s : Cursor) : ForInStep (Array Token) → Cursor → Prop
  | done (close : (token s).text = ")") : FieldName xs s (.done xs) s
  | last (open_ : (token s).text ≠ ")") (id : Named s (token s).text)
      (end_ : (token (advance s)).text ≠ ",") : FieldName xs s (.done (xs.push (token s))) (advance s)
  | more (open_ : (token s).text ≠ ")") (id : Named s (token s).text)
      (comma : (token (advance s)).text = ",") : FieldName xs s (.yield (xs.push (token s))) (advance (advance s))

def FieldNames (s : Cursor) (xs : Array Token) (t : Cursor) :=
  Named s (token s).text ∧ (token (advance s)).text = "," ∧
  Steps FieldName #[token s] (advance (advance s)) xs t

theorem FieldNames.span (h : FieldNames s xs t) : Span s t := by
  have each (xs) : Lifts (FieldName xs) (FieldName xs) s t := by
    intro u x v step
    refine .known ?_ step
    cases step with
    | done _ => exact .refl
    | last _ _ _ => exact .advance
    | more _ _ _ => exact Span.advance.trans .advance
  exact (Span.advance.trans .advance).trans (Lifts.steps each h.2.2).span

def Unpack (p : Parts) (s : Cursor) (cmd : Stmt) (t : Cursor) :=
  ∃ xs u, FieldNames (advance s) xs u ∧ (token u).text = ")" ∧ (token (advance u)).text = ":=" ∧
    ∃ e v, p.value (advance (advance u)) e v ∧ (token v).text = ";" ∧ cmd = .unpack (token s) xs e ∧ t = advance v

theorem Change.unpack (f : Change p q (advance lo) hi) : Lifts (Unpack p) (Unpack q) lo hi := by
  rintro s x t ⟨xs,u,names,close,eq,e,v,h,semi,cmd,rfl⟩
  exact (((f.value h).before ((names.span.trans .advance).trans .advance)).after .advance).lead.map
    fun item => ⟨xs,u,names,close,eq,e,v,item,semi,cmd,rfl⟩

private theorem readNames (kw : (token s).text = "(") :
    ∃ step : Array Token → Parse (ForInStep (Array Token)),
      (statementFrom (token s) = (do
        discard take
        let first ← identifier
        unless ← accept "," do syntaxError (← peek) "record bindings require a comma, including a singleton"
        let names ← loop step #[first]
        expect ")"
        expect ":="
        let e ← expression
        expect ";"
        return .unpack (token s) names e)) ∧
      (∀ xs s out t, Reads (step xs) s out t ↔ FieldName xs s out t) := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · rw [statementFrom.eq_def, kw]
    simp only [forIn_eq]
    exact rfl
  · intro xs s out t
    simp [accept_bind,reads_bind,reads_ite,and_assoc,exists_and_left]
    constructor
    · rintro (⟨close,rfl,rfl⟩ | ⟨start,id,⟨end_,rfl,rfl⟩ | ⟨comma,rfl,rfl⟩⟩)
      · exact .done close
      · exact .last start id end_
      · exact .more start id comma
    · intro h
      cases h with
      | done close => exact .inl ⟨close,rfl,rfl⟩
      | last open_ name end_ => exact .inr ⟨open_,name,.inl ⟨end_,rfl,rfl⟩⟩
      | more open_ name comma => exact .inr ⟨open_,name,.inr ⟨comma,rfl,rfl⟩⟩

theorem unpack_iff (kw : (token s).text = "(") : Reads (statementFrom (token s)) s v t ↔ Unpack current s v t := by
  obtain ⟨step,eq,rule⟩ := readNames kw
  rw [eq]
  simp only [reads_discard, reads_take, accept_bind, reads_bind, reads_ite, reads_peek, reads_syntaxError,
    reads_identifier, reads_expect, reads_pure, and_assoc, exists_and_left, exists_eq_left', loop_iff, Steps.congr rule]
  simp [Unpack, FieldNames, current, and_assoc, exists_and_left, eq_comm]

end ViveProofs.Parser.Commands
