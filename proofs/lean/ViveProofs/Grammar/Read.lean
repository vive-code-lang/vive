-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Notation
import ViveProofs.Grammar.Closure

/-! Read the notation in `surface/spec/grammar.ebnf`. A derivation starts
at the scanner's tokens. Commas bind more tightly than bars. The brackets
and braces apply to the entire expression between matching delimiters.
The reader terminates by consuming tokens or descending a precedence level.
-/

namespace ViveProofs.Grammar
namespace Notation

inductive Operator where
  | comma | bar

inductive Level where
  | atom | combined (op : Operator)

def Operator.symbol : Operator → Char
  | .comma => ','
  | .bar => '|'

def Operator.operand : Operator → Level
  | .comma => .atom
  | .bar => .combined .comma

def Operator.join : Operator → Rule → Rule → Rule
  | .comma => .seq
  | .bar => .alt

def close? : Char → Option Char
  | '(' => some ')'
  | '[' => some ']'
  | '{' => some '}'
  | _ => none

def grouped (mark : Char) (r : Rule) : Rule :=
  match mark with
  | '[' => .optional r
  | '{' => .many r
  | _ => r

def named (s : String) : Rule :=
  if s ∈ lexicalClasses then .token s else .ref s

/-- An EBNF expression at a particular precedence. The last index
    is the unconsumed suffix of the notation token stream. -/
inductive Form : Level → List Token → Rule → List Token → Prop
  | literal : Form .atom (.literal s :: xs) (.literal s) xs
  | name : Form .atom (.name s :: xs) (named s) xs
  | group (opens : close? mark = some stop)
      (body : Form (.combined .bar) xs r (.mark stop :: ys)) :
      Form .atom (.mark mark :: xs) (grouped mark r) ys
  | single (one : Form op.operand xs r ys) : Form (.combined op) xs r ys
  | joined (left : Form op.operand xs a (.mark op.symbol :: mid))
      (right : Form (.combined op) mid b ys) :
      Form (.combined op) xs (op.join a b) ys

/-- Each declaration has exactly one name and one complete expression. -/
inductive Productions : List Token → Rules → Prop
  | nil : Productions [] []
  | cons (body : Form (.combined .bar) xs r (.mark ';' :: ys))
      (tail : Productions ys rules) :
      Productions (.name name :: .mark '=' :: xs) ((name, r) :: rules)

private theorem Form.shorter (h : Form level xs r rest) : rest.length < xs.length := by
  induction h <;> simp only [List.length_cons] at * <;> omega

private structure Parsed (level : Level) (xs : List Token) where
  body : Rule
  rest : List Token
  form : Form level xs body rest

private def rank : Level → Nat
  | .atom => 0
  | .combined .comma => 1
  | .combined .bar => 2

private def expression (level : Level) (xs : List Token) : Except String (Parsed level xs) := do
  match level with
  | .atom =>
    match xs with
    | .literal s :: rest => return ⟨.literal s, rest, .literal⟩
    | .name s :: rest => return ⟨named s, rest, .name⟩
    | .mark c :: more =>
      match opens : close? c with
      | none => throw s!"unexpected '{c}' in grammar expression"
      | some stop =>
        let parsed ← expression (.combined .bar) more
        match ends : parsed.rest with
        | .mark d :: rest =>
          if same : d = stop then
            return ⟨grouped c parsed.body, rest, .group opens (by simpa [ends, same] using parsed.form)⟩
          throw s!"expected '{stop}', found '{d}'"
        | _ => throw s!"missing '{stop}' in grammar expression"
    | [] => throw "incomplete grammar expression"
  | .combined op =>
    let left ← expression op.operand xs
    match suffix : left.rest with
    | .mark symbol :: mid =>
      if matchesOp : symbol = op.symbol then
        have part : Form op.operand xs left.body (.mark op.symbol :: mid) := by
          simpa [suffix, matchesOp] using left.form
        let right ← expression (.combined op) mid
        return ⟨op.join left.body right.body, right.rest, .joined part right.form⟩
      return ⟨left.body, left.rest, .single left.form⟩
    | _ => return ⟨left.body, left.rest, .single left.form⟩
termination_by (xs.length, rank level)
decreasing_by
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
  · apply Prod.Lex.right
    cases op <;> decide
  · apply Prod.Lex.left
    have h := part.shorter
    simp only [List.length_cons] at h
    omega

private def productions (xs : List Token) : Except String {rules // Productions xs rules} := do
  match xs with
  | [] => return ⟨[], .nil⟩
  | .name name :: .mark '=' :: more =>
    let r ← (expression (.combined .bar) more).mapError fun e => s!"{name}: {e}"
    match sep : r.rest with
    | .mark ';' :: rest =>
      have body := sep ▸ r.form
      let tail ← productions rest
      return ⟨(name, r.body) :: tail.val, .cons body tail.property⟩
    | _ => throw s!"expected ';' after grammar production '{name}'"
  | _ => throw "expected a grammar production name and '='"
termination_by xs.length
decreasing_by
  have h := body.shorter
  simp only [List.length_cons] at *
  omega

private def Boundary : Level → List Token → Prop
  | .atom, _ => True
  | .combined .comma, xs => xs.head? ≠ some (.mark ',')
  | .combined .bar, xs => xs.head? ≠ some (.mark ',') ∧ xs.head? ≠ some (.mark '|')

private theorem expression_complete (h : Form level xs r tail) (allowed : Boundary level tail) :
    expression level xs = .ok ⟨r, tail, h⟩ := by
  induction h with
  | literal => rw [expression]; rfl
  | name => rw [expression]; rfl
  | @group mark stop xs r ys opens body ih =>
    have end_ : Boundary (.combined .bar) (.mark stop :: ys) := by
      unfold close? at opens
      split at opens <;> cases opens <;> simp [Boundary]
    rw [expression]
    simp [ih end_, bind, Except.bind, pure, Except.pure]
    split <;> rename_i hit <;> rw [opens] at hit <;> cases hit
    simp
  | @single xs r tail op one ih =>
    have bound : Boundary op.operand tail := by cases op <;> simp_all [Boundary, Operator.operand]
    have end_ : tail.head? ≠ some (.mark op.symbol) := by cases op <;> simp_all [Boundary, Operator.symbol]
    rw [expression]
    simp only [ih bound, bind, Except.bind]
    split <;> simp_all [pure, Except.pure]
  | @joined xs a mid op b ys left right hleft hright =>
    have bound : Boundary op.operand (.mark op.symbol :: mid) := by cases op <;> simp [Boundary, Operator.operand, Operator.symbol]
    rw [expression]
    simp [hleft bound, hright allowed, bind, Except.bind, pure, Except.pure]

private theorem productions_complete (h : Productions xs rules) :
    productions xs = .ok ⟨rules, h⟩ := by
  induction h with
  | nil => rw [productions]; rfl
  | cons body tail ih =>
    have rhs := expression_complete body (by simp [Boundary])
    rw [productions]
    simp [rhs, ih, Except.mapError, bind, Except.bind, pure, Except.pure]

end Notation

/-- Load a complete production table from an EBNF document. -/
def read (text : String) : Except String Rules := do
  let xs ← Notation.scan text
  let p ← Notation.productions xs
  if Closed p.val then return p.val
  throw "expected a closed grammar with unique productions and a program rule"

/-- The table is closed and derives the entire scanned EBNF document.
    In particular every declared production contributes exactly one entry. -/
theorem read_sound (h : read text = .ok rules) :
    Closed rules ∧ ∃ xs, Notation.scan text = .ok xs ∧ Notation.Productions xs rules := by
  unfold read at h
  cases words : Notation.scan text with
  | error e => simp [words, bind, Except.bind] at h
  | ok xs =>
    cases table : Notation.productions xs with
    | error e => simp [words, table, bind, Except.bind] at h
    | ok p =>
      simp only [words, table, bind, Except.bind] at h
      split at h
      · rename_i closed
        cases Except.ok.inj h
        exact ⟨closed, xs, rfl, p.property⟩
      · contradiction

/-- The reader decides exactly the complete, closed production tables of
    the notation grammar. The scanner fixes the input token stream. -/
theorem read_iff :
    read text = .ok rules ↔ Closed rules ∧ ∃ xs, Notation.scan text = .ok xs ∧ Notation.Productions xs rules := by
  refine ⟨read_sound, ?_⟩
  rintro ⟨closed, xs, scan, table⟩
  simp [read, scan, Notation.productions_complete table, closed, bind, Except.bind, pure, Except.pure]

end ViveProofs.Grammar
