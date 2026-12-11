-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Arguments
import ViveProofs.Parser.Decimal
import ViveProofs.Parser.Pattern
import ViveProofs.Grammar.Integer

/-! Located primary expressions in ordinary source. A place or procedure
    with a contextual name shadows the keyword spelling at its use. -/
namespace ViveProofs.Parser
open Vive.Surface
open Vive.Surface.Parser (primary)
open Grammar.Lexical (Integer number_iff)

abbrev BlockRule := ReadRule (Array Stmt)

def keyword (s : Cursor) : String :=
  let name := (token s).text
  if s.hasPlace name then "" else name

theorem keyword_text (h : keyword s = name) (nonempty : name ≠ "") : (token s).text = name := by
  simp only [keyword] at h
  split at h <;> simp_all

def Choice (logical : Bool) (child : ExprRule) (s : Cursor) (e : Expr) (t : Cursor) :=
  ∃ cond u, child 1 (advance s) cond u ∧ (token u).text = "then" ∧
    ∃ yes v, child 1 (advance u) yes v ∧ (token v).text = "else" ∧
      ∃ no, child 1 (advance v) no t ∧
        e = if logical then .call {token s with text := "if word"} #[cond,yes,no]
            else .matchValue (token s) cond #[({token u with text := "true"},#[],token u,yes),
                                              ({token v with text := "false"},#[],token v,no)]

theorem choose_lifts {child other : ExprRule} (f : Lifts (child 1) (other 1) (advance lo) hi) :
    Lifts (Choice logical child) (Choice logical other) lo hi := by
  rintro s x t ⟨cond,u,a,then_,yes,v,b,else_,no,c,eq⟩
  exact (((f a).after .advance).seq (((f b).after .advance).seq (f c) And.intro)
    fun a ⟨b,c⟩ => ⟨cond,u,a,then_,yes,v,b,else_,no,c,eq⟩).lead

def Initial (child : ExprRule) (body : BlockRule) (word : String) (s : Cursor) (e : Expr) (t : Cursor) : Prop :=
  match word with
  | "." | ".." | "[" => False
  | "if" => Choice false child s e t
  | "!" | "-" | "~" => ∃ a, child 12 (advance s) a t ∧ e = .unary (token s) a
  | "match" => MatchValue child s e t
  | "await" => ∃ a, child 12 (advance s) a t ∧ e = .awaitTask (token s) a
  | "spawn" => Named (advance s) (token (advance s)).text ∧
      ∃ b, body (advance (advance s)) b t ∧ e = .spawn (token (advance s)) b
  | "true" | "false" => e = .boolean (token s).toSite ((token s).text == "true") ∧ t = advance s
  | "(" => ∃ u, child 1 (advance s) e u ∧ (token u).text = ")" ∧ t = advance u
  | _ => if (token s).isDecimal then e = .name (token s) ∧ t = advance s
    else if (token s).text.front.isDigit then
      ∃ n, Integer (token s).text n ∧ e = .literal (token s) n ∧ t = advance s
    else Reference child s e t

theorem integer_read : Reads (number tok) s n t ↔ Integer tok.text n ∧ s = t := by
  rw [← finish_iff, number_iff]

theorem initial_iff (value : s.logicalFrame = false) :
    Reads (primary (token s) false word) s e t ↔ Initial ReadExpr (Reads block) word s e t := by
  unfold Initial
  split
  all_goals try exact matchValue_iff
  all_goals try solve
    | rw [primary]
      simp [Choice, reads_bind, reads_discard, ReadExpr, and_assoc, exists_and_left, eq_comm] <;> simp [and_comm, and_assoc, and_left_comm]
  by_cases decimal : (token s).isDecimal = true
  · rw [primary] <;> try assumption
    simp [decimal,reads_bind,reads_discard,eq_comm,and_comm]
  simp only [decimal,Bool.false_eq_true,↓reduceIte]
  split
  · rename_i digit
    rw [primary] <;> try assumption
    simp [decimal,digit, reads_bind, reads_discard, integer_read, and_assoc, exists_and_left, eq_comm] <;> simp [and_comm, and_assoc, and_left_comm]
  · exact primary_reference_iff value (by simp_all [headWords]) (by simp_all)

/-- The first token selects a primary form. Suffixes apply before the
    enclosing level compares the next operator. -/
def Term (child : ExprRule) (body : BlockRule) (s : Cursor) (e : Expr) (t : Cursor) : Prop :=
  ∃ a u, Initial child body (keyword s) s a u ∧ Suffix false child a u e t

def Floors (child other : ExprRule) (lo hi : Cursor) :=
  ∀ n, 0 < n → n ≤ 12 → Lifts (child n) (other n) lo hi

structure Substitution (child other : ExprRule) (body body' : BlockRule) (lo hi : Cursor) : Prop where
  floors : Floors child other (advance lo) hi
  block : Lifts body body' (advance lo) hi

theorem Substitution.full (f : Substitution child other body body' lo hi) :
    Lifts (child 1) (other 1) (advance lo) hi := f.floors 1 (by decide) (by decide)

theorem Substitution.operand (f : Substitution child other body body' lo hi) :
    Lifts (child 12) (other 12) (advance lo) hi := f.floors 12 (by decide) (by decide)

theorem Substitution.initial (f : Substitution child other body body' lo hi) (word) :
    Lifts (Initial child body word) (Initial other body' word) lo hi := by
  intro s x t h
  unfold Initial at h ⊢
  split at h
  all_goals try contradiction
  all_goals try solve
    | obtain ⟨a, child, eq⟩ := h
      exact (f.operand child).lead.map fun v => ⟨a, v, eq⟩
  · exact choose_lifts f.full h
  · exact Lifts.matchValue f.full h
  · obtain ⟨name, b, read, eq⟩ := h
    exact ((f.block read).before .advance).lead.map fun v => ⟨name,b,v,eq⟩
  all_goals try solve
    | obtain ⟨eq,rfl⟩ := h
      exact .known .advance ⟨eq,rfl⟩
  · obtain ⟨u, read, close, rfl⟩ := h
    exact ((f.full read).after .advance).lead.map fun v => ⟨u,v,close,rfl⟩
  by_cases decimal : (token s).isDecimal = true
  · simp only [decimal,↓reduceIte] at h ⊢
    obtain ⟨e,rfl⟩ := h
    exact .known .advance ⟨e,rfl⟩
  simp only [decimal,Bool.false_eq_true,↓reduceIte] at h ⊢
  split
  · split at h
    · obtain ⟨n,val,eq,rfl⟩ := h
      exact .known .advance ⟨n,val,eq,rfl⟩
    · contradiction
  · split at h
    · contradiction
    · exact Lifts.reference f.full h

theorem Substitution.term (f : Substitution child other body body' lo hi) :
    Lifts (Term child body) (Term other body') lo hi := by
  rintro s x t ⟨a, u, start, post⟩
  exact (f.initial _ start).seq (Lifts.suffix f.full _ post) fun head tail => ⟨a,u,head,tail⟩

/-- A term from lexical input includes the spelling of any decimal
    selected by the fast dispatch on its first token. -/
def LexicalTerm (child : ExprRule) (body : BlockRule) (s : Cursor) (e : Expr) (t : Cursor) :=
  ((token s).isDecimal → DecimalSpelling (token s)) ∧ Term child body s e t

theorem Substitution.lexicalTerm (f : Substitution child other body body' lo hi) :
    Lifts (LexicalTerm child body) (LexicalTerm other body') lo hi := by
  rintro s e t ⟨decimal,term⟩
  exact (f.term term).map fun v => ⟨decimal,v⟩

theorem operand_iff (value : s.logicalFrame = false) :
    Infix.Operand s e t ↔ Term ReadExpr (Reads block) s e t := by
  simp only [Infix.Operand, Term, keyword, initial_iff value, postfix_iff]

end ViveProofs.Parser
