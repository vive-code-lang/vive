-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Cursor
import ViveProofs.Parser.Pass

/-! The parser consumes located tokens from one array. The next position
    belongs to the returned cursor. Reading a name, a delimiter or an
    integer has precise effects on that position. -/

namespace ViveProofs.Parser
open Vive.Surface
open scoped Pass.Recursion

theorem operandName_self (t : Token) (plain : ¬Vive.Identifier.privateName t.text) :
    t.operandName = t := by
  simp [Token.operandName,Token.privateSpelling?,plain]

def token (s : Cursor) (offset : Nat := 0) : Token :=
  (s.tokens[s.pos + offset]?).getD s.tokens.back!

def advance (s : Cursor) : Cursor :=
  {s with pos := s.pos + 1}

@[simp] theorem peekAt_eq (s : Cursor) : peekAt n s = .ok (token s n) s := rfl

@[simp] theorem peek_eq (s : Cursor) : peek s = .ok (token s) s := rfl

@[simp] theorem take_eq (s : Cursor) : take s = .ok (token s) (advance s) := by
  simp only [take, bind, EStateM.bind, peek_eq]
  rfl

@[simp] theorem reads_peekAt : Reads (peekAt n) s t u ↔ token s n = t ∧ s = u := by simp [Reads]
@[simp] theorem reads_peek : Reads peek s t u ↔ token s = t ∧ s = u := by simp [Reads]
@[simp] theorem reads_take : Reads take s t u ↔ token s = t ∧ advance s = u := by simp [Reads]
@[simp] theorem reads_error : ¬ Reads (parseError t code msg) s (x : α) u := by intro h; cases h
@[simp] theorem reads_syntaxError : ¬ Reads (syntaxError t msg) s (x : α) u := reads_error

theorem accept_eq (s : Cursor) :
    accept word s = if (token s).text = word then .ok true (advance s) else .ok false s := by
  unfold accept
  simp only [bind, EStateM.bind, peek_eq]
  by_cases same : (token s).text = word <;> simp [same] <;> rfl

@[simp] theorem reads_typeSpelling :
    Reads (typeSpelling r) s word t ↔ r = .ok word ∧ s = t := by
  cases r <;> simp [typeSpelling]

@[simp] theorem reads_accept_yes : Reads (accept word) s true t ↔ (token s).text = word ∧ advance s = t := by
  simp only [Reads, accept_eq]
  split <;> simp_all

@[simp] theorem reads_accept_no : Reads (accept word) s false t ↔ (token s).text ≠ word ∧ s = t := by
  simp only [Reads, accept_eq]
  split <;> simp_all

theorem accept_bind (f : Bool → Parse α) :
    Reads (accept word >>= f) s x t ↔
      ((token s).text = word ∧ Reads (f true) (advance s) x t) ∨
      ((token s).text ≠ word ∧ Reads (f false) s x t) := by
  rw [reads_bind]
  simp [and_assoc, exists_and_left, or_comm]

@[simp] theorem reads_expect {u : Unit} : Reads (expect word) s u t ↔ (token s).text = word ∧ advance s = t := by
  cases u
  unfold expect
  rw [reads_bind]
  simp

/-- Logical fields and fresh places use the physical identifier alphabet.
    Expansion can mark a name before its declaration. -/
def Named (s : Cursor) (n : String) : Prop :=
  Vive.Identifier.valid n ∨ n.front = '`' ∨ s.hasPlace n ∨ Vive.Identifier.privateName n

theorem acceptsName_iff : s.acceptsName n ↔ Named s n := by
  simp [Cursor.acceptsName,Named,or_assoc]

@[simp] theorem named_eof : Named s "<eof>" ↔ s.hasPlace "<eof>" := by
  have invalid : Vive.Identifier.valid "<eof>" = false := by decide +kernel
  have bare : "<eof>".front ≠ '`' := by decide +kernel
  have literal : Vive.Identifier.privateName "<eof>" = false := by decide +kernel
  simp [Named,validName,invalid,bare,literal]

@[simp] theorem reads_identifier : Reads identifier s n t ↔
    token s = n ∧ Named s n.text ∧ advance s = t := by
  unfold identifier readName
  simp only [reads_bind, reads_take, reads_get, and_assoc, exists_and_left, exists_eq_left']
  have same : (advance s).acceptsName (token s).text = s.acceptsName (token s).text := rfl
  rw [same, ← acceptsName_iff]
  by_cases eq : token s = n <;> split <;> simp_all

@[simp] theorem reads_declaredName : Reads declaredName s n t ↔
    token s = n ∧ validName n.text ∧ advance s = t := by
  unfold declaredName readName
  simp only [reads_bind, reads_take, reads_get, and_assoc, exists_and_left, exists_eq_left']
  by_cases eq : token s = n <;> split <;> simp_all

/-- A read preserves every cursor field except its position. -/
def context (s : Cursor) := {s with pos := 0}

structure Span (s t : Cursor) : Prop where
  same : context t = context s
  forward : s.pos ≤ t.pos

namespace Span
theorem refl : Span s s := ⟨rfl, Nat.le_refl _⟩
theorem advance : Span s (advance s) := ⟨rfl, Nat.le_succ _⟩
theorem trans (h : Span s t) (k : Span t u) : Span s u :=
  ⟨k.same.trans h.same, Nat.le_trans h.forward k.forward⟩
theorem path (h : Span s t) : t.path = s.path := by
  have e := congrArg Cursor.path h.same
  exact e
theorem tokens (h : Span s t) : t.tokens = s.tokens := by
  have e := congrArg Cursor.tokens h.same
  exact e
theorem names (h : Span s t) : t.hasPlace n = s.hasPlace n := congrArg (·.hasPlace n) h.same
theorem named (h : Span s t) : Named t n ↔ Named s n := by simp [Named,h.names]
end Span

/-- A numeral ends at a type delimiter or operator, or at the end of the span. -/
def WholeNumbers (ts : Array Token) (first stop : Nat) : Prop :=
  ∀ i, first ≤ i → i+1 < stop → ts[i]!.operandName.text.front.isDigit →
    ¬(ts[i+1]!.operandName.text.front.isAlphanum ∨ ts[i+1]!.operandName.text.front = '_')

theorem splitNumber_iff (ts : Array Token) (first stop : Nat) :
    Parser.splitNumber? ts first stop = none ↔ WholeNumbers ts first stop := by
  rw [Parser.splitNumber?]
  split
  · rename_i more
    dsimp only
    split
    · rename_i bad
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at bad
      exact iff_of_false (by simp) (fun ok => ok first (by omega) more bad.1 bad.2)
    · rename_i safe
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at safe
      rw [splitNumber_iff ts (first+1) stop]
      constructor
      · intro tail i lower upper digit joined
        by_cases head : i = first
        · subst i; exact safe ⟨digit,joined⟩
        · exact tail i (by omega) upper digit joined
      · exact fun all i left right => all i (by omega) right
  · exact iff_of_true rfl (fun _ _ _ => by omega)
termination_by stop - first

end ViveProofs.Parser
