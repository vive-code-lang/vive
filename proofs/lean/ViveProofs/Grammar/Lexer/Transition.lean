-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Leading

/-! Connect one production scanner step to the maximal scalar span of the
    selected category. Each recursive continuation is at the exact byte
    offset and source coordinates prescribed by the same span. -/
namespace ViveProofs.Grammar.Lexer
open ViveProofs.Text
open Vive.Surface (Site Token failAt)
open Vive.Surface.Lexer

private theorem quote_span (h : Suffix s pos (c :: cs)) (l k : Nat) (ok : Quote c) :
    Delimited Lexeme (c :: cs) pos (.atPosition l k)
      ((quoteEnd s (lead c) (Offset.first pos) (k+1) false).map (linePosition l)) := by
  apply Delimited.prepend (form := ThroughQuote c) _ Lexeme.not_nil (fun _ _ _ => Lexeme.quote_tail ok)
  have end_ := quoteEnd_spec ok (Offset.first pos) (h.forward ok.ascii) l (k+1) false
  simpa only [ThroughQuote, Offset.first, ok.ascii.lead, ok.ascii.size, tick, if_neg ok.not_lf, Site.atPosition] using end_

theorem bytePrefix_eq (h : Suffix s pos (c :: cs)) :
    (bytePrefix s pos (lead c)).toNat = if c = 'b' then prefixWidth cs else 0 := by
  unfold bytePrefix
  simp only [bne_iff_ne,ne_eq,lead_eq (d := 'b') (by decide)]
  by_cases b : c = 'b'
  · subst c
    have tail := h.forward (by decide)
    have q := tail.head_eq (c := '"') (by decide) (by decide)
    have packing : (byteAt s (pos+1) == ascii 'e' && byteAt s (pos+2) == ascii '"') ↔
        cs.head? = some 'e' ∧ cs.tail.head? = some '"' := by
      cases cs with
      | nil => simp [tail.eof,ascii]
      | cons d ds =>
        rw [tail.byte]
        simpa using tail.pair_eq (a := 'e') (b := '"') (by decide) (by decide) (by decide)
    simp only [not_true_eq_false,if_false,if_true,prefixWidth,packing,beq_iff_eq,q]
    split <;> first | rfl | split <;> rfl
  · simp [b]

theorem bytePrefix_zero (h : Suffix s pos (c :: cs)) :
    bytePrefix s pos (lead c) = 0 ↔ ¬(c = 'b' ∧ prefixWidth cs ≠ 0) := by
  rw [← UInt8.toNat_inj,bytePrefix_eq h]
  split <;> simp_all

private theorem binary_span (h : Suffix s pos ('b' :: cs)) (l k : Nat) (mark : prefixWidth cs ≠ 0) :
    Delimited Binary ('b' :: cs) pos (.atPosition l k)
      ((quoteEnd s (ascii '"') ((Offset.first pos).add (prefixWidth cs)) (k+1+prefixWidth cs) false).map (linePosition l)) := by
  have empty : ¬ByteBody [] := by intro q; cases q
  apply Delimited.prefixed
  rcases prefixWidth_cases mark with ⟨xs,rfl⟩ | ⟨xs,rfl⟩
  · apply Delimited.prepend (form := ThroughQuote '"') _ empty (fun _ _ _ => ByteBody.raw_iff)
    exact quoteEnd_spec (by decide) ((Offset.first pos).add 1) ((h.forward (by decide)).forward (by decide)) l (k+2) false
  · have after (w) : ByteBody ('e' :: w) ↔ Prefixed '"' (ThroughQuote '"') w := by
      constructor
      · intro body; cases body; exact ⟨_,rfl,by assumption⟩
      · rintro ⟨_,rfl,body⟩; exact .packed body
    apply Delimited.prepend _ empty (fun w _ _ => after w)
    apply Delimited.prefixed
    exact quoteEnd_spec (by decide) ((Offset.first pos).add 2)
      (((h.forward (by decide)).forward (by decide)).forward (by decide)) l (k+3) false

/-- An emitted token or a skipped span. -/
def Category.emitted (kind : Category) (piece : List Char) := if kind.visible then some (String.mk piece) else none

abbrev Continue (α : Type) := Nat → Nat → Nat → Option String → Except String α

def resumed (k : Continue α) (pos : Nat) (site : Site) (kind : Category) (piece : List Char) :=
  let after := advance site piece
  k (pos + width piece) after.line after.column (kind.emitted piece)

/-- A lexical step at a scalar boundary reports its specified failure
    or supplies the maximal span to the caller's continuation. -/
def Effect (k : Continue α) (path : String) (pos : Nat) (site : Site)
    (kind : Category) (c : Char) (cs : List Char) (run : Except String α) :=
  (Missing (kind.form c) (c :: cs) ∧ run = failAt path site "S_SYNTAX" (kind.message c)) ∨
    ∃ piece rest, Longest (kind.form c) (c :: cs) piece rest ∧ piece ≠ [] ∧
      run = resumed k pos site kind piece

private theorem consumed_step {kind : Category} (i : Offset pos) (after : Site) (h : Suffix s pos (c :: cs))
    (ok : Consumed (kind.form c) (c :: cs) pos site (i.val,after)) :
    Effect k path pos site kind c cs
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

private theorem nonempty {piece : List Char} (h : piece ≠ []) : ¬(String.mk piece).isEmpty := by
  have n := width_pos h
  rw [String.isEmpty, beq_iff_eq]
  exact fun eq => Nat.ne_of_gt n (String.Pos.mk.inj eq)

private theorem bare_step (h : Suffix s pos (c :: cs)) (ordinary : ¬Quote c)
    (unprefixed : ¬(c = 'b' ∧ prefixWidth cs ≠ 0)) :
    let site := Site.atPosition line col
    let (i,w) := word s pos (lead c)
    Effect k path pos site .token c cs
      (if w.isEmpty then failAt path site "S_SYNTAX" (unexpected (s.get ⟨pos⟩))
       else k i.val line (col + (i.val-pos)) (some w)) := by
  have spec := word_longest h ordinary unprefixed
  rw [h.getByte] at spec
  obtain ⟨piece, rest, best, off, eq⟩ | ⟨empty, miss⟩ := spec
  · have ne : piece ≠ [] := fun eq => Lexeme.not_nil (eq ▸ best.valid)
    dsimp only
    rw [eq, if_neg (nonempty ne)]
    refine .inr ⟨piece, rest, best, ne, ?_⟩
    rw [resumed, off, advance_plain _ _ (best.valid.plain best.split ordinary unprefixed)]
    simp [Nat.add_sub_cancel_left, Site.atPosition, Category.emitted,Category.visible]
  · dsimp only
    rw [empty, if_pos (show "".isEmpty by decide), h.char]
    exact .inl ⟨miss, rfl⟩

theorem scanStep_effect (h : Suffix s pos (c :: cs)) (k : Continue α) :
    Effect k path pos (.atPosition line col) (select c cs) c cs
      (scanStep s path pos line col h.inside (fun i => k i.val)) := by
  have spec := leading_spec h line col
  rw [scanStep]
  cases hit : leading s pos line col h.inside with
  | skip i l c' =>
    rw [hit] at spec
    obtain ⟨skip,span⟩ := spec
    simpa only [skip, Bool.false_eq_true,if_false,Site.atPosition] using
      consumed_step (path := path) (k := k) i (.atPosition l c') h span
  | unfinished =>
    rw [hit] at spec
    rw [spec.1]
    exact .inl ⟨spec.2,rfl⟩
  | visible b =>
    rw [hit] at spec
    obtain ⟨rfl,kind⟩ := spec
    simp only [kind,beq_iff_eq,bytePrefix_zero h,bytePrefix_eq h]
    by_cases prefix_ : c = 'b' ∧ prefixWidth cs ≠ 0
    · obtain ⟨rfl,mark⟩ := prefix_
      simp only [true_and,if_pos mark,if_neg (not_not_intro mark),if_true,beq_self_eq_true,Bool.true_or]
      have got := binary_span h line col mark
      cases hit : quoteEnd s (ascii '"') ((Offset.first pos).add (prefixWidth cs)) (col+1+prefixWidth cs) false with
      | none => rw [hit] at got; exact .inl ⟨got,rfl⟩
      | some p =>
        obtain ⟨i,k⟩ := p
        rw [hit] at got
        exact consumed_step i (.atPosition line k) h got
    have zero : (if c = 'b' then prefixWidth cs else 0) = 0 := by split <;> simp_all
    simp only [if_neg prefix_,if_pos prefix_,zero,Nat.add_zero,
      show (Offset.first pos).add 0 = Offset.first pos from rfl,
      Quote, Bool.and_eq_true, Bool.or_eq_true,beq_iff_eq,
      lead_eq (d := '"') (by decide), lead_eq (d := '`') (by decide)]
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
      simpa only using bare_step (k := k) (path := path) (line := line) (col := col) h ordinary prefix_

/-- Continue the production scan immediately after the selected scalar span. -/
def resume (s path : String) (pos : Nat) (site : Site) (out : Array Token)
    (kind : Category) (piece : List Char) :=
  let after := advance site piece
  scanTokens s path (pos + width piece) after.line after.column (out ++ (kind.keep site piece).toArray)

/-- At a scalar boundary the only production alternatives are the
    category's specified failure or the recursive continuation. -/
def Transition (s path : String) (pos : Nat) (site : Site) (out : Array Token)
    (kind : Category) (c : Char) (cs : List Char) (run : Except String (Array Token)) :=
  (Missing (kind.form c) (c :: cs) ∧ run = failAt path site "S_SYNTAX" (kind.message c)) ∨
    ∃ piece rest, Longest (kind.form c) (c :: cs) piece rest ∧ piece ≠ [] ∧
      run = resume s path pos site out kind piece

theorem transition (h : Suffix s pos (c :: cs)) :
    Transition s path pos (.atPosition line col) out (select c cs) c cs
      (scanTokens s path pos line col out) := by
  let site := Site.atPosition line col
  let k : Continue (Array Token) := fun i l c spelling =>
    scanTokens s path i l c (match spelling with | some text => out.push (site.token text) | none => out)
  have step : scanTokens s path pos line col out =
      scanStep s path pos line col h.inside (fun i => k i.val) := by
    rw [scanTokens,dif_pos h.inside]; rfl
  rw [step]
  rcases scanStep_effect (path := path) (line := line) (col := col) h k with error | ok
  · exact .inl error
  · obtain ⟨piece,rest,best,live,eq⟩ := ok
    refine .inr ⟨piece,rest,best,live,?_⟩
    rw [eq]
    unfold resume resumed Category.keep Category.emitted
    cases (select c cs).visible <;> simp [k,site]

end ViveProofs.Grammar.Lexer
