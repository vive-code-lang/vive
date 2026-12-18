-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Integer
import ViveProofs.Parser.Suffix
import ViveProofs.Parser.Logical.Bracket

/-! Primary forms in a logical frame. A conditional value lowers to
    the `if word` call with three arguments. A quoted token retains
    its source spelling. Qualified names admit balanced type arguments
    and a rest argument in the call list. -/
namespace ViveProofs.Parser
open Vive.Surface

def keyword (s : Cursor) := (token s).text

/-- Each child starts after the first token of the enclosing expression. -/
def Substitution (child other : ExprRule) (lo hi : Cursor) :=
  ∀ n, Lifts (child n) (other n) (advance lo) hi

namespace Logical
open Vive.Surface.Parser (primary)
open Grammar.Lexical (Integer)

def Choose (child : ExprRule) (s : Cursor) (e : Expr) (t : Cursor) :=
  ∃ cond u, child 1 (advance s) cond u ∧ ((token u).text = "then" ∧ (token u).lexical) ∧
    ∃ yes v, child 1 (advance u) yes v ∧ ((token v).text = "else" ∧ (token v).lexical) ∧
      ∃ no, child 1 (advance v) no t ∧
        e = .call {token s with text := "if word"} #[cond,yes,no]

theorem choose_lifts {child other : ExprRule} (f : Lifts (child 1) (other 1) (advance lo) hi) :
    Lifts (Choose child) (Choose other) lo hi := by
  rintro s x t ⟨cond,u,a,then_,yes,v,b,else_,no,c,eq⟩
  exact (((f a).after .advance).seq (((f b).after .advance).seq (f c) And.intro)
    fun a ⟨b,c⟩ => ⟨cond,u,a,then_,yes,v,b,else_,no,c,eq⟩).lead

def Head (child : ExprRule) (word : String) (s : Cursor) (e : Expr) (t : Cursor) : Prop :=
  match word with
  | "." => Applications.Contextual child s e t
  | ".." => (token s).lexical ∧ (token (advance s)).text = "0" ∧
      e = .unary (token s) (.literal (token (advance s)) 0) ∧ t = advance (advance s)
  | "if" => (token s).lexical ∧ Choose child s e t
  | "match" | "spawn" => False
  | "[" => Bracket child s e t
  | "!" | "-" | "~" => (token s).lexical ∧ ∃ a, child 12 (advance s) a t ∧ e = .unary (token s) a
  | "await" => (token s).lexical ∧ ∃ a, child 12 (advance s) a t ∧ e = .awaitTask (token s) a
  | "true" | "false" => e = .boolean (token s).toSite ((token s).text == "true") ∧ t = advance s
  | "(" => ∃ v u, child 1 (advance s) v u ∧ (token u).text = ")" ∧ e = v.grouped ∧ t = advance u
  | _ => if Vive.Core.ByteLiterals.quoted (token s).text then e = .name (token s) ∧ t = advance s
    else if (token s).isDecimal then e = .name (token s) ∧ t = advance s
    else if (token s).text.front.isDigit then
      ∃ n, Integer (token s).text n ∧ e = .literal (token s) n ∧ t = advance s
    else if (token s).negativeCell then
      let digits := {token s with text := (token s).text.drop 1}
      ∃ n, Integer digits.text n ∧ e = .unary {token s with text := "-"} (.literal digits n) ∧ t = advance s
    else Applications.Qualified child s e t

def Atom (child : ExprRule) (s : Cursor) (e : Expr) (t : Cursor) :=
  ∃ base u, Head child (keyword s) s base u ∧ Suffix child ((token s).integerValue base) u e t

theorem head_lifts (f : Substitution child other lo hi) (word) :
    Lifts (Head child word) (Head other word) lo hi := by
  intro s e t h
  unfold Head at h ⊢
  split at h
  · exact Applications.contextual_lifts (f 1) h
  · obtain ⟨op,zero,eq,rfl⟩ := h
    exact .known (Span.advance.trans .advance) ⟨op,zero,eq,rfl⟩
  · exact (choose_lifts (f 1) h.2).map (And.intro h.1)
  all_goals try contradiction
  · exact bracket_lifts (f 1) h
  all_goals try solve
    | obtain ⟨op,a,read,eq⟩ := h
      exact (f 12 read).lead.map fun v => ⟨op,a,v,eq⟩
    | obtain ⟨eq,rfl⟩ := h
      exact .known .advance ⟨eq,rfl⟩
  · obtain ⟨value,u,read,close,eq,rfl⟩ := h
    exact ((f 1 read).after .advance).lead.map fun v => ⟨value,u,v,close,eq,rfl⟩
  by_cases quoted : Vive.Core.ByteLiterals.quoted (token s).text = true
  · simp only [quoted,↓reduceIte] at h ⊢
    obtain ⟨eq,rfl⟩ := h
    exact .known .advance ⟨eq,rfl⟩
  simp only [quoted,↓reduceIte] at h ⊢
  by_cases decimal : (token s).isDecimal = true
  · simp only [decimal,↓reduceIte] at h ⊢
    obtain ⟨eq,rfl⟩ := h
    exact .known .advance ⟨eq,rfl⟩
  simp only [decimal,↓reduceIte] at h ⊢
  by_cases num : (token s).text.front.isDigit = true
  · simp only [num,↓reduceIte] at h ⊢
    obtain ⟨n,val,eq,rfl⟩ := h
    exact .known .advance ⟨n,val,eq,rfl⟩
  simp only [num,↓reduceIte] at h ⊢
  by_cases neg : (token s).negativeCell = true <;> simp only [neg,↓reduceIte] at h ⊢
  · obtain ⟨n,val,eq,rfl⟩ := h
    exact .known .advance ⟨n,val,eq,rfl⟩
  · exact Applications.substitute (f 1) h

theorem atom_lifts (f : Substitution child other lo hi) :
    Lifts (Atom child) (Atom other) lo hi := by
  rintro s x t ⟨a,u,h,post⟩
  exact (head_lifts f _ h).seq (Lifts.suffix (f 1) _ post) fun b p => ⟨a,u,b,p⟩

theorem head_iff : Reads (primary (token s) word) s e t ↔ Head ReadExpr word s e t := by
  unfold Head
  split
  · exact Applications.contextual_iff
  all_goals try exact bracket_iff
  all_goals try solve
    | rw [primary]
      simp [Choose,reads_bind,reads_discard,ReadExpr,and_assoc,exists_and_left] <;>
        simp only [eq_comm,and_comm,and_assoc,and_left_comm] <;> simp
  split
  · rename_i quoted
    rw [primary] <;> try assumption
    simp [quoted,reads_bind,reads_discard,eq_comm,and_comm]
  · rename_i quoted
    by_cases decimal : (token s).isDecimal = true
    · rw [primary] <;> try assumption
      simp [quoted,decimal,reads_bind,reads_discard,eq_comm,and_comm]
    simp only [decimal,Bool.false_eq_true,↓reduceIte]
    split
    · rename_i digit
      rw [primary] <;> try assumption
      simp [quoted,decimal,digit,reads_bind,reads_discard,integer_read,and_assoc,exists_and_left,eq_comm] <;>
        simp only [eq_comm,and_comm,and_assoc,and_left_comm] <;> simp
    · rename_i digit
      split
      · rename_i negative
        rw [primary] <;> try assumption
        simp [quoted,decimal,digit,negative,reads_bind,reads_discard,integer_read,and_assoc,exists_and_left,eq_comm] <;>
          simp only [eq_comm,and_comm,and_assoc,and_left_comm] <;> simp
      · exact Applications.qualified_iff (by simp_all [headWords]) (by simp_all) (by simp_all) (by simp_all)

end Logical
end ViveProofs.Parser
