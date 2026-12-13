-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Rules

/-! A leading lexical step skips a complete whitespace or comment
    span, identifies the first byte of a visible operand, or
    reports that a block comment has no closing delimiter. -/
namespace ViveProofs.Grammar.Lexer
open ViveProofs.Text
open Vive.Surface (Site Token failAt)
open Vive.Surface.Lexer

theorem Delimited.prefixed (h : Delimited form src (pos + c.utf8Size) (tick site c) res) :
    Delimited (Prefixed c form) (c :: src) pos site res :=
  h.prepend (by simp [Prefixed]) (fun _ _ _ => by simp [Prefixed])

private theorem line_span (h : Suffix s pos (c :: cs)) (plain : Plain c) (l k : Nat) :
    Consumed SingleLine (c :: cs) pos (.atPosition l k)
      (linePosition l (lineEnd s (Offset.first pos) (k+1))) := by
  apply Consumed.prepend (form := SingleLine) _ (fun _ _ _ => by simp [SingleLine, Run, plain.2])
  have end_ := lineEnd_longest (Offset.first pos) (h.forward plain.1) l (k+1)
  simpa only [plain.1.size, Offset.first, tick, if_neg plain.2, Site.atPosition] using end_

private theorem block_span (h : Suffix s pos ('/' :: '*' :: cs)) (l k : Nat) :
    Delimited Block ('/' :: '*' :: cs) pos (.atPosition l k)
      ((blockEnd s ((Offset.first pos).add 1) l (k+2)).map blockPosition) := by
  apply Delimited.prefixed
  apply Delimited.prefixed
  exact blockEnd_spec ((Offset.first pos).add 1) ((h.forward (by decide)).forward (by decide)) l (k+2)

private theorem blank (small : Ascii c) :
    Consumed (Category.space.form mode c) (c :: cs) pos site ((Offset.first pos).val,tick site c) := by
  refine ⟨[c], cs, ⟨rfl, rfl, ?_⟩, ?_⟩
  · intro w _ _ eq
    change w = [c] at eq
    subst w
    exact Nat.le_refl _
  · simp [Offset.first, small.size]

def Before (kind : Category) (mode : Bool) (site : Site) (c : Char) (cs : List Char) (action : Leading pos) : Prop :=
  match action with
  | .visible b => b = lead c ∧ kind =
      if c = 'b' ∧ cs.head? = some '"' then .binary else if mode = true ∧ Quote c then .quoted else .token
  | .skip i l k => kind.visible = false ∧ Consumed (kind.form mode c) (c :: cs) pos site (i.val,.atPosition l k)
  | .unfinished => kind = .block ∧ Missing Block (c :: cs)

theorem leading_spec (h : Suffix s pos (c :: cs)) (mode : Bool) (line col : Nat) :
    Before (select mode c cs) mode (.atPosition line col) c cs (leading s mode pos line col h.inside) := by
  have linePair := h.pair_eq (a := '/') (b := '/') (by decide) (by decide) (by decide)
  have blockPair := h.pair_eq (a := '/') (b := '*') (by decide) (by decide) (by decide)
  rw [leading,h.getByte]
  unfold lineComment
  dsimp only
  change (lead c == ascii '/' && byteAt s (pos+1) == ascii '/') ↔ _ at linePair
  change (lead c == ascii '/' && byteAt s (Offset.first pos).val == ascii '*') ↔ _ at blockPair
  simp only [select, Quote, Bool.or_eq_true, linePair, blockPair, Bool.and_eq_true, beq_iff_eq,
    lead_eq (d := '\n') (by decide), lead_eq (d := ' ') (by decide), lead_eq (d := '\t') (by decide),
    lead_eq (d := '\r') (by decide), lead_eq (d := '#') (by decide),
    lead_eq (d := '"') (by decide), lead_eq (d := '`') (by decide), or_assoc]
  split
  · rename_i newline
    subst c
    exact ⟨rfl,blank (by decide)⟩
  split
  · rename_i space
    rcases space with rfl | rfl | rfl <;> exact ⟨rfl,blank (by decide)⟩
  split
  · rename_i comment
    have plain : Plain c := by rcases comment with ⟨_, rfl⟩ | ⟨rfl,_⟩ <;> decide
    have got := line_span h plain line col
    exact ⟨rfl,got⟩
  split
  · rename_i block
    obtain ⟨rfl, star⟩ := block
    cases cs with
    | nil => contradiction
    | cons d ds =>
      cases Option.some.inj star
      have got := block_span h line col
      cases hit : blockEnd s ((Offset.first pos).add 1) line (col+2) with
      | none => rw [hit] at got; exact ⟨rfl,got⟩
      | some p =>
        obtain ⟨i,l,k⟩ := p
        rw [hit] at got
        exact ⟨rfl,got⟩
  · exact ⟨rfl,rfl⟩

end ViveProofs.Grammar.Lexer
