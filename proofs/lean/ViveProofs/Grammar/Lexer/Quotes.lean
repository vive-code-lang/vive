-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Position

/-! Mixed syntax quotes a string or a physical symbol. This grammar
    describes the lexical span up to the first unescaped delimiter.
    A backslash protects the following scalar on the same line. The
    literal reader separately checks the spelling of each escape. -/
namespace ViveProofs.Grammar.Lexer
open ViveProofs.Text
open Vive.Surface (Site)
open Vive.Surface.Lexer

def Quote (mark : Char) : Prop := mark = '"' ∨ mark = '`'

instance (mark : Char) : Decidable (Quote mark) := by unfold Quote; infer_instance

theorem Quote.ascii (q : Quote mark) : Ascii mark := by rcases q with rfl | rfl <;> decide

private theorem Quote.not_slash (q : Quote mark) : mark ≠ '\\' := by rcases q with rfl | rfl <;> decide

theorem Quote.not_lf (q : Quote mark) : mark ≠ '\n' := by rcases q with rfl | rfl <;> decide

/-- Lexical contents beginning just after the opening delimiter. In the
    escaped state, the first scalar belongs to the preceding backslash. -/
inductive QuoteTail (mark : Char) : Bool → List Char → Prop
  | close : QuoteTail mark false [mark]
  | plain (line : c ≠ '\n') (keep : c ≠ mark) (ordinary : c ≠ '\\')
      (rest : QuoteTail mark false cs) : QuoteTail mark false (c :: cs)
  | slash (rest : QuoteTail mark true cs) : QuoteTail mark false ('\\' :: cs)
  | escaped (line : c ≠ '\n') (rest : QuoteTail mark false cs) : QuoteTail mark true (c :: cs)

abbrev ThroughQuote (mark : Char) := QuoteTail mark false

private theorem QuoteTail.not_nil : ¬QuoteTail mark esc [] := by intro h; cases h

theorem QuoteTail.line (q : Quote mark) (h : QuoteTail mark esc cs) : SingleLine cs := by
  induction h with
  | close => simp [SingleLine, Run, q.not_lf]
  | plain no _ _ _ ih => exact List.forall_mem_cons.mpr ⟨no, ih⟩
  | slash _ ih => exact List.forall_mem_cons.mpr ⟨by decide, ih⟩
  | escaped no _ ih => exact List.forall_mem_cons.mpr ⟨no, ih⟩

private theorem quote_lf (q : Quote mark) : Missing (QuoteTail mark esc) ('\n' :: cs) := by
  rintro (_ | ⟨x, xs⟩) _ eq valid
  · exact QuoteTail.not_nil valid
  · obtain ⟨rfl, _⟩ := List.cons.inj eq
    exact valid.line q _ (List.mem_cons_self ..) rfl

private theorem close_longest (q : Quote mark) : Longest (ThroughQuote mark) (mark :: cs) [mark] cs := by
  refine ⟨rfl, .close, ?_⟩
  intro w r split valid
  cases valid with
  | close => exact Nat.le_refl _
  | plain _ notMark _ _ => exact (notMark (List.cons.inj split).1.symm).elim
  | slash _ => exact (q.not_slash (List.cons.inj split).1).elim

private theorem body_iff (line : c ≠ '\n') (keep : ¬(c = mark ∧ esc = false)) :
    QuoteTail mark esc (c :: cs) ↔ QuoteTail mark (!esc && c == '\\') cs := by
  constructor
  · intro h
    cases h with
    | close => exact (keep ⟨rfl, rfl⟩).elim
    | plain _ _ no rest => simpa [beq_eq_false_iff_ne.mpr no] using rest
    | slash rest => exact rest
    | escaped _ rest => exact rest
  · intro tail
    cases esc with
    | true => exact .escaped line tail
    | false =>
      by_cases slash : c = '\\'
      · subst c
        exact .slash tail
      · exact .plain line (fun eq => keep ⟨eq, rfl⟩) slash (by simpa [beq_eq_false_iff_ne.mpr slash] using tail)

/-- Appending more input leaves a closed quote at the same boundary. -/
theorem QuoteTail.longest (q : Quote mark) (body : QuoteTail mark esc cs) (rest : List Char) :
    Longest (QuoteTail mark esc) (cs ++ rest) cs rest := by
  induction body with
  | close => exact close_longest q
  | plain line keep ordinary body ih =>
    apply ih.prepend (.plain line keep ordinary body)
    intro w _ _ hit
    have tail := (body_iff line (fun h => keep h.1)).mp hit
    simpa [beq_eq_false_iff_ne.mpr ordinary] using tail
  | slash body ih =>
    apply ih.prepend (.slash body)
    intro w _ _ hit
    exact (body_iff (by decide) (fun h => q.not_slash h.1.symm)).mp hit
  | escaped line body ih =>
    apply ih.prepend (.escaped line body)
    intro w _ _ hit
    exact (body_iff line (fun h => Bool.noConfusion h.2)).mp hit

/-- A missing delimiter is exactly an unfinished quoted token. Otherwise
    the returned offset and column are those of the following scalar. -/
theorem quoteEnd_spec (q : Quote mark) (i : Offset start) (h : Suffix s i.val cs) (line col : Nat) (esc : Bool) :
    Delimited (QuoteTail mark esc) cs i.val (.atPosition line col)
      ((quoteEnd s (ascii mark) i col esc).map (linePosition line)) := by
  induction cs generalizing i col esc with
  | nil =>
    rw [quoteEnd, dif_neg (by rw [h.empty]; exact Nat.lt_irrefl _)]
    rintro (_ | ⟨_, _⟩) _ eq valid
    · exact QuoteTail.not_nil valid
    · cases eq
  | cons c cs ih =>
    rw [quoteEnd, dif_pos h.inside, h.getByte]
    dsimp only
    have slash : (lead c == ascii '\\') = (c == '\\') := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, lead_eq (d := '\\') (by decide)]
    simp only [slash, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
      lead_eq (d := '\n') (by decide), lead_eq q.ascii]
    split
    · rename_i lf
      subst c
      exact quote_lf q
    · rename_i no
      split
      · rename_i closed
        obtain ⟨rfl, rfl⟩ := closed
        refine ⟨_, _, close_longest q, ?_⟩
        simp [linePosition, Offset.next, h.next, tick, q.not_lf, Site.atPosition]
      · rename_i keep
        have next := ih (i.next s) h.next_tail (col+1) (!esc && c == '\\')
        apply Delimited.prepend (form := QuoteTail mark _) _ QuoteTail.not_nil (fun _ _ _ => body_iff no keep)
        simpa only [tick, if_neg no, Site.atPosition, Offset.next, h.next] using next

end ViveProofs.Grammar.Lexer
