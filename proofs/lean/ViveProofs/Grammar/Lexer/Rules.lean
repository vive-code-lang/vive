-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Lexeme
import ViveProofs.Grammar.Lexer.Comments

/-! The implemented S-LEX-001 profiles on a Unicode source. Comment openers
    take priority over punctuation. A recognized span consumes the longest
    scalar prefix in its class. Failure requires absence of a matching
    prefix and reports its first source coordinate. -/
namespace ViveProofs.Grammar.Lexer
open Vive.Surface (Site Token failAt)

def Prefixed (c : Char) (form : Spelling) : Spelling := fun xs => ∃ tail, xs = c :: tail ∧ form tail

def Block : Spelling := Prefixed '/' (Prefixed '*' ThroughBlock)

def Binary : Spelling := Prefixed 'b' (Prefixed '"' (ThroughQuote '"'))

inductive Category where
  | space
  | line
  | block
  | binary
  | quoted
  | token
  deriving DecidableEq

def select (mixed : Bool) (c : Char) (cs : List Char) : Category :=
  if c = '\n' then .space
  else if c = ' ' ∨ c = '\t' ∨ c = '\r' then .space
  else if (mixed = true ∧ c = '#') ∨ (c = '/' ∧ cs.head? = some '/') then .line
  else if c = '/' ∧ cs.head? = some '*' then .block
  else if c = 'b' ∧ cs.head? = some '"' then .binary
  else if mixed = true ∧ Quote c then .quoted
  else .token

def Category.form (kind : Category) (mixed : Bool) (c : Char) : Spelling :=
  match kind with
  | .space => (· = [c])
  | .line => SingleLine
  | .block => Block
  | .binary => Binary
  | .quoted | .token => Lexeme mixed

def Category.visible : Category → Bool
  | .space | .line | .block => false
  | .binary | .quoted | .token => true

def Category.message (kind : Category) (c : Char) : String :=
  match kind with
  | .block => "unterminated block comment"
  | .binary | .quoted => "unterminated quoted operand"
  | _ => s!"unexpected character '{c}'"

def Category.keep (kind : Category) (site : Site) (piece : List Char) : List Token :=
  if kind.visible then [site.token (String.mk piece)] else []

/-- The exact scanned output includes the lexer's end token. Intermediate
    tokens are emitted at the coordinate of their first scalar. -/
inductive Scan (mixed : Bool) (path : String) : Site → List Char → Except String (List Token) → Prop
  | eof : Scan mixed path site [] (.ok [site.token "<eof>"])
  | consume (best : Longest ((select mixed c cs).form mixed c) (c :: cs) piece rest)
      (nonempty : piece ≠ []) (tail : Scan mixed path (advance site piece) rest result) :
      Scan mixed path site (c :: cs) (result.map ((select mixed c cs).keep site piece ++ ·))
  | reject (miss : Missing ((select mixed c cs).form mixed c) (c :: cs)) :
      Scan mixed path site (c :: cs) (failAt path site "S_SYNTAX" ((select mixed c cs).message c))

/-- A known maximal prefix determines the first step of a scan. -/
theorem Scan.consume_iff (best : Longest ((select mixed c cs).form mixed c) (c :: cs) piece rest)
    (live : piece ≠ []) :
    Scan mixed path site (c :: cs) result ↔
      ∃ after, Scan mixed path (advance site piece) rest after ∧
        result = after.map ((select mixed c cs).keep site piece ++ ·) := by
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
    Scan true path site ((c :: cs) ++ rest) result ↔
      ∃ after, Scan true path (advance site (c :: cs)) rest after ∧
        result = after.map (site.token (String.mk (c :: cs)) :: ·) := by
  have kind : select true c (cs ++ rest) = .quoted := by
    rcases q with rfl | rfl <;> simp [select, Quote]
  have best : Longest ((select true c (cs ++ rest)).form true c) (c :: (cs ++ rest)) (c :: cs) rest := by
    rw [kind]
    exact Lexeme.quoted_longest q body rest
  rw [List.cons_append, Scan.consume_iff best (by simp), kind]
  rfl

theorem Scan.binary_iff (body : ThroughQuote '"' cs) :
    Scan mode path site (('b' :: '"' :: cs) ++ rest) result ↔
      ∃ after, Scan mode path (advance site ('b' :: '"' :: cs)) rest after ∧
        result = after.map (site.token (String.mk ('b' :: '"' :: cs)) :: ·) := by
  have kind : select mode 'b' ('"' :: (cs ++ rest)) = .binary := by simp [select]
  have best : Longest ((select mode 'b' ('"' :: (cs ++ rest))).form mode 'b')
      ('b' :: '"' :: (cs ++ rest)) ('b' :: '"' :: cs) rest := by
    rw [kind]
    apply (body.longest (by decide) rest).prependTwo
    · exact ⟨_,rfl,_,rfl,body⟩
    · simp [Category.form,Binary,Prefixed]
  rw [List.cons_append,List.cons_append, Scan.consume_iff best (by simp), kind]
  rfl

/-- The vocabulary and maximality rule uniquely determine the token array
    or located diagnostic. -/
theorem Scan.unique (h : Scan mode path site cs result) (g : Scan mode path site cs other) : result = other := by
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
