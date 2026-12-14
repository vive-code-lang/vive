-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Lists
import ViveProofs.Parser.Syntax

/-! Retaining located source for the next reader. A successful scan
    ends at the first token outside the requested class. -/
namespace ViveProofs.Parser.Frames
open Vive.Surface (Token Cursor Parse peek peekAt take)
open Vive.Surface.Parser (takePrefix)
open scoped Vive.Surface.Pass.Recursion

abbrev Lookahead := Token → Token → Bool

def includes (keep : Lookahead) (s : Cursor) := keep (token s) (token s 1) = true

inductive TokenPrefix (keep : Lookahead) : Cursor → List Token → Cursor → Prop
  | stop (no : ¬ includes keep s) : TokenPrefix keep s [] s
  | more (yes : includes keep s) (tail : TokenPrefix keep (advance s) xs t) :
      TokenPrefix keep s (token s :: xs) t

theorem TokenPrefix.stopHere (h : TokenPrefix keep s xs t) : ¬ includes keep t := by
  induction h <;> assumption

theorem TokenPrefix.span (h : TokenPrefix keep s xs t) : Span s t := by
  induction h with
  | stop => exact .refl
  | more _ _ ih => exact Span.advance.trans ih

theorem TokenPrefix.segment (h : TokenPrefix keep s xs t) : Segment s.tokens s.pos xs t.pos := by
  induction h with
  | stop => exact .nil
  | more _ _ ih => exact .next ih

private theorem past (past : s.tokens.size ≤ s.pos) : token s i = Cursor.terminal s.tokens := by
  simp [token,Array.getElem?_eq_none (show s.tokens.size ≤ s.pos + i by omega)]

private theorem TokenPrefix.here (h : TokenPrefix keep s xs t) (yes : includes keep s) : s.pos < s.tokens.size := by
  by_cases inside : s.pos < s.tokens.size
  · exact inside
  have start : s.tokens.size ≤ s.pos := by omega
  exfalso
  have last : t.tokens.size ≤ t.pos := by rw [h.span.tokens]; exact Nat.le_trans start h.span.forward
  apply h.stopHere
  simpa only [includes,past start,past last,h.span.tokens] using yes

theorem TokenPrefix.bound (h : TokenPrefix keep s xs t) (at_ : s.pos ≤ s.tokens.size) : t.pos ≤ s.tokens.size := by
  induction h with
  | stop => exact at_
  | more yes tail ih => exact ih ((TokenPrefix.more yes tail).here yes)

theorem TokenPrefix.extract (h : TokenPrefix keep s xs t) : (s.tokens.extract s.pos t.pos).toList = xs := by
  rw [Array.toList_extract]
  by_cases e : s.pos ≤ s.tokens.size
  · exact (h.segment.slice (h.bound e)).symm
  cases h with
  | stop => simp
  | more yes tail => exact False.elim (e (Nat.le_of_lt ((TokenPrefix.more yes tail).here yes)))

private def step (keep : Lookahead) (_ : PUnit) : Parse (ForInStep PUnit) := do
  if keep (← peek) (← peekAt 1) then
    discard take
    return .yield ()
  return .done ()

private theorem done_iff : Reads (step keep a) s (.done b) t ↔ ¬ includes keep s ∧ s = t := by
  cases b
  simp [step,reads_ite,includes,and_assoc,exists_and_left]

private theorem next_iff : Reads (step keep a) s (.yield b) t ↔ includes keep s ∧ advance s = t := by
  cases b
  simp [step,reads_ite,includes,and_assoc,exists_and_left]

private theorem scanned (h : Steps (fun i => Reads (step keep i)) a s b t) : ∃ xs, TokenPrefix keep s xs t := by
  induction h with
  | done stop => obtain ⟨no,rfl⟩ := done_iff.mp stop; exact ⟨[],.stop no⟩
  | more first _ ih =>
    obtain ⟨yes,rfl⟩ := next_iff.mp first
    obtain ⟨xs,tail⟩ := ih
    exact ⟨_,.more yes tail⟩

private theorem TokenPrefix.steps (h : TokenPrefix keep s xs t) : Steps (fun i => Reads (step keep i)) () s () t := by
  induction h with
  | stop no => exact .done (done_iff.mpr ⟨no,rfl⟩)
  | more yes _ ih => exact .more (next_iff.mpr ⟨yes,rfl⟩) ih

theorem takePrefix_iff : Reads (takePrefix keep) s xs t ↔ TokenPrefix keep s xs.toList t := by
  change Reads (get >>= fun c => forIn Lean.Loop.mk () (fun _ => step keep) >>= fun _ =>
    get >>= fun d => pure (c.tokens.extract c.pos d.pos)) s xs t ↔ _
  simp [forIn_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨_,_,read,rfl,rfl⟩
    obtain ⟨ys,ok⟩ := scanned read
    rwa [ok.extract]
  · intro h
    exact ⟨(),t,h.steps,rfl,Array.toList_inj.mp h.extract⟩

end ViveProofs.Parser.Frames
