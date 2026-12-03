-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Rules

/-! Connect one production scanner step to the maximal scalar span of the
    selected category. Each recursive continuation is at the exact byte
    offset and source coordinates prescribed by the same span. -/
namespace ViveProofs.Grammar.Lexer
open ViveProofs.Text
open Vive.Surface (Site Token failAt)
open Vive.Surface.Lexer

private theorem Delimited.prefixed (h : Delimited form src (pos + c.utf8Size) (tick site c) res) :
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

private theorem quote_span (h : Suffix s pos (c :: cs)) (l k : Nat) (ok : mode = true ∧ Quote c) :
    Delimited (Lexeme mode) (c :: cs) pos (.atPosition l k)
      ((quoteEnd s (lead c) (Offset.first pos) (k+1) false).map (linePosition l)) := by
  apply Delimited.prepend (form := ThroughQuote c) _ Lexeme.not_nil (fun _ _ _ => Lexeme.quote_tail ok.1 ok.2)
  have end_ := quoteEnd_spec ok.2 (Offset.first pos) (h.forward ok.2.ascii) l (k+1) false
  simpa only [ThroughQuote, Offset.first, ok.2.ascii.lead, ok.2.ascii.size, tick, if_neg ok.2.not_lf, Site.atPosition] using end_

/-- An emitted token or a skipped span. -/
def Category.emitted (kind : Category) (piece : List Char) := if kind.visible then some (String.mk piece) else none

abbrev Continue (α : Type) := Nat → Nat → Nat → Option String → Except String α

def resumed (k : Continue α) (pos : Nat) (site : Site) (kind : Category) (piece : List Char) :=
  let after := advance site piece
  k (pos + width piece) after.line after.column (kind.emitted piece)

/-- A lexical step at a scalar boundary reports its specified failure
    or supplies the maximal span to the caller's continuation. -/
def Effect (k : Continue α) (path : String) (mode : Bool) (pos : Nat) (site : Site)
    (kind : Category) (c : Char) (cs : List Char) (run : Except String α) :=
  (Missing (kind.form mode c) (c :: cs) ∧ run = failAt path site "S_SYNTAX" (kind.message c)) ∨
    ∃ piece rest, Longest (kind.form mode c) (c :: cs) piece rest ∧ piece ≠ [] ∧
      run = resumed k pos site kind piece

private theorem consumed_step {kind : Category} (i : Offset pos) (after : Site) (h : Suffix s pos (c :: cs))
    (ok : Consumed (kind.form mode c) (c :: cs) pos site (i.val,after)) :
    Effect k path mode pos site kind c cs
      (k i.val after.line after.column
        (if kind.visible then some (s.extract ⟨pos⟩ ⟨i.val⟩) else none)) := by
  obtain ⟨piece, rest, best, eq⟩ := ok
  obtain ⟨off, rfl⟩ := Prod.mk.inj eq
  have live : piece ≠ [] := by
    rintro rfl
    have := i.property
    rw [width_nil] at off
    omega
  refine .inr ⟨piece, rest, best, live, ?_⟩
  rw [best.split] at h
  simp only [resumed,Category.emitted,off,h.extract]

private theorem blank_step (h : Suffix s pos (c :: cs)) (small : Ascii c) :
    Effect k path mode pos site .space c cs
      (k (Offset.first pos).val (tick site c).line (tick site c).column none) := by
  apply consumed_step (Offset.first pos) (tick site c) h
  refine ⟨[c], cs, ⟨rfl, rfl, ?_⟩, ?_⟩
  · intro w _ _ eq
    change w = [c] at eq
    subst w
    exact Nat.le_refl _
  · simp [Offset.first, small.size]

private theorem nonempty {piece : List Char} (h : piece ≠ []) : ¬(String.mk piece).isEmpty := by
  have n := width_pos h
  rw [String.isEmpty, beq_iff_eq]
  exact fun eq => Nat.ne_of_gt n (String.Pos.mk.inj eq)

private theorem bare_step (h : Suffix s pos (c :: cs)) (ordinary : ¬(mode = true ∧ Quote c)) :
    let site := Site.atPosition line col
    let (i,w) := word s mode pos (lead c)
    Effect k path mode pos site .token c cs
      (if w.isEmpty then failAt path site "S_SYNTAX" s!"unexpected character '{s.get ⟨pos⟩}'"
       else k i.val line (col + (i.val-pos)) (some w)) := by
  have spec := word_longest h ordinary
  rw [h.getByte] at spec
  obtain ⟨piece, rest, best, off, eq⟩ | ⟨empty, miss⟩ := spec
  · have ne : piece ≠ [] := fun eq => Lexeme.not_nil (eq ▸ best.valid)
    dsimp only
    rw [eq, if_neg (nonempty ne)]
    refine .inr ⟨piece, rest, best, ne, ?_⟩
    rw [resumed, off, advance_plain _ _ (best.valid.plain best.split ordinary)]
    simp [Nat.add_sub_cancel_left, Site.atPosition, Category.emitted,Category.visible]
  · dsimp only
    rw [empty, if_pos (show "".isEmpty by decide), h.char]
    exact .inl ⟨miss, rfl⟩

theorem scanStep_effect (h : Suffix s pos (c :: cs)) (k : Continue α) :
    Effect k path mode pos (.atPosition line col) (select mode c cs) c cs
      (scanStep s path mode pos line col h.inside (fun i => k i.val)) := by
  have linePair := h.pair_eq (a := '/') (b := '/') (by decide) (by decide) (by decide)
  have blockPair := h.pair_eq (a := '/') (b := '*') (by decide) (by decide) (by decide)
  rw [scanStep,h.getByte]
  dsimp only
  change (lead c == ascii '/' && byteAt s (Offset.first pos).val == ascii '/') ↔ _ at linePair
  change (lead c == ascii '/' && byteAt s (Offset.first pos).val == ascii '*') ↔ _ at blockPair
  simp only [select, Quote, Bool.or_eq_true, linePair, blockPair, Bool.and_eq_true, beq_iff_eq,
    lead_eq (d := '\n') (by decide), lead_eq (d := ' ') (by decide), lead_eq (d := '\t') (by decide),
    lead_eq (d := '\r') (by decide), lead_eq (d := '#') (by decide),
    lead_eq (d := '"') (by decide), lead_eq (d := '`') (by decide), or_assoc]
  split
  · rename_i newline
    subst c
    exact blank_step h (by decide)
  split
  · rename_i space
    rcases space with rfl | rfl | rfl <;> exact blank_step h (by decide)
  split
  · rename_i comment
    have plain : Plain c := by rcases comment with ⟨_, rfl⟩ | ⟨rfl,_⟩ <;> decide
    have got := line_span h plain line col
    let p := lineEnd s (Offset.first pos) (col+1)
    exact consumed_step (kind := .line) p.1 (.atPosition line p.2) h got
  split
  · rename_i block
    obtain ⟨rfl, star⟩ := block
    cases cs with
    | nil => contradiction
    | cons d ds =>
      cases Option.some.inj star
      have got := block_span h line col
      cases hit : blockEnd s ((Offset.first pos).add 1) line (col+2) with
      | none => rw [hit] at got; exact .inl ⟨got, rfl⟩
      | some p =>
        obtain ⟨i,l,k⟩ := p
        rw [hit] at got
        exact consumed_step i (.atPosition l k) h got
  split
  · rename_i quote
    have got := quote_span h line col quote
    cases hit : quoteEnd s (lead c) (Offset.first pos) (col+1) false with
    | none => rw [hit] at got; exact .inl ⟨got, rfl⟩
    | some p =>
      obtain ⟨i,k⟩ := p
      rw [hit] at got
      exact consumed_step i (.atPosition line k) h got
  · rename_i ordinary
    exact bare_step h ordinary

/-- Continue the production scan immediately after the selected scalar span. -/
def resume (s path : String) (mode : Bool) (pos : Nat) (site : Site) (out : Array Token)
    (kind : Category) (piece : List Char) :=
  let after := advance site piece
  scanTokens s path mode (pos + width piece) after.line after.column (out ++ (kind.keep site piece).toArray)

/-- At a scalar boundary the only production alternatives are the
    category's specified failure or the recursive continuation. -/
def Transition (s path : String) (mode : Bool) (pos : Nat) (site : Site) (out : Array Token)
    (kind : Category) (c : Char) (cs : List Char) (run : Except String (Array Token)) :=
  (Missing (kind.form mode c) (c :: cs) ∧ run = failAt path site "S_SYNTAX" (kind.message c)) ∨
    ∃ piece rest, Longest (kind.form mode c) (c :: cs) piece rest ∧ piece ≠ [] ∧
      run = resume s path mode pos site out kind piece

theorem transition (h : Suffix s pos (c :: cs)) :
    Transition s path mode pos (.atPosition line col) out (select mode c cs) c cs
      (scanTokens s path mode pos line col out) := by
  let site := Site.atPosition line col
  let k : Continue (Array Token) := fun i l c spelling =>
    scanTokens s path mode i l c (match spelling with | some text => out.push (site.token text) | none => out)
  have step : scanTokens s path mode pos line col out =
      scanStep s path mode pos line col h.inside (fun i => k i.val) := by
    rw [scanTokens,dif_pos h.inside]; rfl
  rw [step]
  rcases scanStep_effect (path := path) (mode := mode) (line := line) (col := col) h k with error | ok
  · exact .inl error
  · obtain ⟨piece,rest,best,live,eq⟩ := ok
    refine .inr ⟨piece,rest,best,live,?_⟩
    rw [eq]
    unfold resume resumed Category.keep Category.emitted
    cases (select mode c cs).visible <;> simp [k,site]

end ViveProofs.Grammar.Lexer
