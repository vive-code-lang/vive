-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Headers.Tokens

/-! Grouping nonterminal tokens by their source lines preserves their stream order. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation.Headers
open Vive.Editor

open Vive.Surface (Token lexFrame)
open Position (Before Spelling)
open Grammar.Lexer (lexMixed_located)

def real (ts : List Token) := ts.filter (·.text != "<eof>")

def onLine (ts : List Token) (n : Nat) := ts.filter (·.line == n)

def below (ts : List Token) (n : Nat) := ts.filter (·.line > n)

theorem real_at {text : String} {ts : Array Token} (stream : Grammar.Lexer.LocatedStream mode (.atPosition 1 1) text.toList ts.toList)
    (mem : t ∈ real ts.toList) : Nonempty (Spelling text t) := by
  obtain ⟨found,no⟩ := List.mem_filter.mp mem
  obtain ⟨body,eq,all_⟩ := stream
  rw [eq] at found
  rcases List.mem_append.mp found with left|right
  · exact Position.spelling (all_ _ left)
  cases List.mem_singleton.mp right
  change ("<eof>" != "<eof>") = true at no
  simp at no

theorem real_token (lexed : lexFrame path text 1 = .ok ts) (mem : t ∈ real ts.toList) : Nonempty (Spelling text t) :=
  real_at (lexMixed_located lexed) mem

theorem line_mono (lt : Before t v) : t.line ≤ v.line := by
  change t.line < v.line ∨ t.line = v.line ∧ _ at lt
  omega

private theorem no_row {xs : List Token} (h : ∀ t ∈ xs, n < t.line) : onLine xs n = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro t mem
  have := h t mem
  simp;omega

/-- Splitting a sorted token stream by consecutive rows preserves
    the original lexical order inside each row and across the cut. -/
theorem group {xs : List Token} (h : xs.Pairwise Before) (n : Nat) : below xs n = onLine xs (n+1) ++ below xs (n+1) := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    have tail := ih h.tail
    by_cases low : t.line ≤ n
    · simpa [below,onLine,show ¬ n<t.line by omega,show t.line ≠ n+1 by omega,show ¬ n+1<t.line by omega] using tail
    by_cases same : t.line = n+1
    · simpa [below,onLine,same] using tail
    have no : onLine ts (n+1) = [] := no_row (fun v mem => Nat.lt_of_lt_of_le (by omega) (line_mono (List.pairwise_cons.mp h |>.1 v mem)))
    rw [no,List.nil_append] at tail
    unfold onLine at no
    simpa [below,onLine,same,no,show n<t.line by omega,show n+1<t.line by omega] using tail

end Navigation.Headers

end ViveProofs.Diagnostics.Editor
