-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Lexeme
import ViveProofs.Grammar.Lexer.Comments

/-! The S-LEX-001 lexical rules over Unicode scalars. Comment openers
    take priority over punctuation. A recognized span consumes the longest
    scalar prefix in its class. Failure requires absence of a matching
    prefix and reports its first source coordinate. -/
namespace ViveProofs.Grammar.Lexer
open Vive.Surface (Site Token failAt)

def Prefixed (c : Char) (form : Spelling) : Spelling := fun xs => ∃ tail, xs = c :: tail ∧ form tail

def Block : Spelling := Prefixed '/' (Prefixed '*' ThroughBlock)

def Binary : Spelling := Prefixed 'b' ByteBody

inductive Category where
  | space
  | line
  | block
  | binary
  | quoted
  | token
  deriving DecidableEq

def select (c : Char) (cs : List Char) : Category :=
  if c = '\n' then .space
  else if c = ' ' ∨ c = '\t' ∨ c = '\r' then .space
  else if c = '#' ∨ (c = '/' ∧ cs.head? = some '/') then .line
  else if c = '/' ∧ cs.head? = some '*' then .block
  else if c = 'b' ∧ prefixWidth cs ≠ 0 then .binary
  else if Quote c then .quoted
  else .token

def Category.form (kind : Category) (c : Char) : Spelling :=
  match kind with
  | .space => (· = [c])
  | .line => SingleLine
  | .block => Block
  | .binary => Binary
  | .quoted | .token => Lexeme

def Category.visible : Category → Bool
  | .space | .line | .block => false
  | .binary | .quoted | .token => true

def Category.message (kind : Category) (c : Char) : String :=
  match kind with
  | .block => "unterminated block comment"
  | .binary | .quoted => "unterminated quoted operand"
  | _ => if c == ';' then "unexpected ';'. The newline ends this statement."
         else s!"unexpected character '{c}'"

def Category.keep (kind : Category) (site : Site) (piece : List Char) : List Token :=
  if kind.visible then [site.token (String.mk piece)] else []

/-- The exact scanned output includes the lexer's end token. Intermediate
    tokens are emitted at the coordinate of their first scalar. -/
inductive Scan (path : String) : Site → List Char → Except String (List Token) → Prop
  | eof : Scan path site [] (.ok [site.token "<eof>"])
  | consume (best : Longest ((select c cs).form c) (c :: cs) piece rest)
      (nonempty : piece ≠ []) (tail : Scan path (advance site piece) rest result) :
      Scan path site (c :: cs) (result.map ((select c cs).keep site piece ++ ·))
  | reject (miss : Missing ((select c cs).form c) (c :: cs)) :
      Scan path site (c :: cs) (failAt path site "S_SYNTAX" ((select c cs).message c))

/-- A known maximal prefix determines the first step of a scan. -/
theorem Scan.consume_iff (best : Longest ((select c cs).form c) (c :: cs) piece rest)
    (live : piece ≠ []) :
    Scan path site (c :: cs) result ↔
      ∃ after, Scan path (advance site piece) rest after ∧
        result = after.map ((select c cs).keep site piece ++ ·) := by
  constructor
  · intro run
    cases run with
    | reject miss => exact (best.exists miss).elim
    | consume choice _ tail =>
      obtain ⟨rfl, rfl⟩ := best.unique choice
      exact ⟨_, tail, rfl⟩
  · rintro ⟨_, tail, rfl⟩
    exact .consume best live tail

theorem Scan.quoted_iff (q : Quote c) (body : ThroughQuote c cs) :
    Scan path site ((c :: cs) ++ rest) result ↔
      ∃ after, Scan path (advance site (c :: cs)) rest after ∧
        result = after.map (site.token (String.mk (c :: cs)) :: ·) := by
  have kind : select c (cs ++ rest) = .quoted := by
    rcases q with rfl | rfl <;> simp [select, Quote]
  have best : Longest ((select c (cs ++ rest)).form c) (c :: (cs ++ rest)) (c :: cs) rest := by
    rw [kind]
    exact Lexeme.quoted_longest q body rest
  rw [List.cons_append, Scan.consume_iff best (by simp), kind]
  rfl

theorem Scan.bytes_iff (body : ByteBody cs) :
    Scan path site (('b' :: cs) ++ rest) result ↔
      ∃ after, Scan path (advance site ('b' :: cs)) rest after ∧
        result = after.map (site.token (String.mk ('b' :: cs)) :: ·) := by
  have kind : select 'b' (cs ++ rest) = .binary := by simp [select,body.mark]
  have best : Longest ((select 'b' (cs ++ rest)).form 'b')
      ('b' :: (cs ++ rest)) ('b' :: cs) rest := by
    rw [kind]
    refine ⟨rfl,⟨_,rfl,body⟩,?_⟩
    rintro _ tail eq ⟨_,rfl,quoted⟩
    exact (Lexeme.binary_longest body rest).longest _ tail eq (.binary quoted)
  rw [List.cons_append, Scan.consume_iff best (by simp), kind]
  rfl

theorem Scan.binary_iff (body : ThroughQuote '"' cs) :
    Scan path site (('b' :: '"' :: cs) ++ rest) result ↔
      ∃ after, Scan path (advance site ('b' :: '"' :: cs)) rest after ∧
        result = after.map (site.token (String.mk ('b' :: '"' :: cs)) :: ·) :=
  Scan.bytes_iff (.raw body)

/-- The vocabulary and maximality rule uniquely determine the token array
    or located diagnostic. -/
theorem Scan.unique (h : Scan path site cs result) (g : Scan path site cs other) : result = other := by
  induction h generalizing other with
  | eof => cases g; rfl
  | consume best _ tail ih =>
    cases g with
    | reject miss => exact (best.exists miss).elim
    | consume choice _ run =>
      obtain ⟨rfl, rfl⟩ := best.unique choice
      rw [ih run]
  | reject miss =>
    cases g with
    | reject _ => rfl
    | consume choice _ _ => exact (choice.exists miss).elim

end ViveProofs.Grammar.Lexer
