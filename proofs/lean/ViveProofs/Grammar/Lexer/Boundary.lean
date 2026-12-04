-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Transition

/-! Determine whether the final maximal lexical span of a body replacement
    is a line comment. All characters in a block comment belong to its one
    span, including any line-comment openers within it. -/
namespace ViveProofs.Grammar.Lexer
open ViveProofs.Text
open Vive.Surface (Site Token)
open Vive.Surface.Lexer

inductive Boundary : List Char → Bool → Prop
  | empty : Boundary [] false
  | last (best : Longest ((select false c cs).form false c) (c :: cs) piece []) :
      Boundary (c :: cs) (decide (select false c cs = .line))
  | more (best : Longest ((select false c cs).form false c) (c :: cs) piece (d :: ds))
      (live : piece ≠ []) (tail : Boundary (d :: ds) flag) : Boundary (c :: cs) flag

theorem Boundary.unique (a : Boundary cs flag) (b : Boundary cs other) : flag = other := by
  induction a generalizing other with
  | empty => cases b; rfl
  | last best =>
    cases b with
    | last _ => rfl
    | more same _ _ => cases (best.unique same).2
  | more best _ tail ih =>
    cases b with
    | last same => cases (best.unique same).2
    | more same _ run =>
      exact ih ((best.unique same).2.symm ▸ run)

def marker (s : String) (pos : Nat) := lineComment s false pos (byteAt s pos)

private theorem line_kind : select false c cs = .line ↔ c = '/' ∧ cs.head? = some '/' := by
  by_cases h : c = '/' ∧ cs.head? = some '/'
  · simp [select, h.1, h.2]
  · simp only [select, Bool.false_eq_true, false_and, false_or, h, if_false, iff_false]
    repeat' first | split | decide

theorem marker_iff (h : Suffix s pos (c :: cs)) : marker s pos = decide (select false c cs = .line) := by
  have pair := h.pair_eq (a := '/') (b := '/') (by decide) (by decide) (by decide)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, line_kind]
  unfold marker lineComment
  rw [byteAt, dif_pos h.inside, h.getByte]
  exact pair

private theorem observes (h : Suffix s pos (c :: cs))
    (ok : scanMore s path false (fun i _ => marker s i) pos line col h.inside out = .ok flag) :
    Boundary (c :: cs) flag := by
  let site := Site.atPosition line col
  let k : Continue Bool := fun i l c word =>
    if live : i < s.utf8ByteSize then
      scanMore s path false (fun i _ => marker s i) i l c live
        (match word with | some text => out.push (site.token text) | none => out)
    else .ok (marker s pos)
  rw [scanMore] at ok
  change scanStep s path false pos line col h.inside (fun i => k i.val) = .ok flag at ok
  obtain ⟨_, error⟩ | ⟨piece, rest, best, live, next⟩ :=
    scanStep_effect (path := path) (mode := false) (line := line) (col := col) h k
  · rw [error] at ok; cases ok
  rw [next, resumed] at ok
  have rem := Suffix.advance (best.split ▸ h)
  cases rest with
  | nil =>
    have atEnd : ¬pos + width piece < s.utf8ByteSize := by rw [rem.empty]; exact Nat.lt_irrefl _
    simp only [k, dif_neg atEnd, Except.ok.injEq, marker_iff h] at ok
    rw [←ok]
    exact .last best
  | cons d ds =>
    simp only [k, dif_pos rem.inside] at ok
    exact .more best live (observes rem ok)
termination_by cs.length
decreasing_by
  have eq := congrArg List.length best.split
  simp only [List.length_append, List.length_cons] at eq
  have n : 0 < piece.length := by cases piece <;> first | contradiction | simp
  omega

theorem scan_boundary (h : Suffix s pos cs)
    (ok : scanWith s path false (fun i _ => marker s i) pos line col out = .ok flag) :
    Boundary cs flag := by
  unfold scanWith at ok
  cases cs with
  | nil =>
    have atEnd : ¬pos < s.utf8ByteSize := by rw [h.empty]; exact Nat.lt_irrefl _
    rw [dif_neg atEnd] at ok
    have no : marker s pos = false := by
      unfold marker lineComment
      rw [byteAt, dif_neg atEnd]
      rfl
    change Except.ok (marker s pos) = .ok flag at ok
    rw [←Except.ok.inj ok, no]
    exact .empty
  | cons c cs =>
    rw [dif_pos h.inside] at ok
    exact observes h ok

theorem Boundary.dangling (h : Boundary src flag) (open_ : flag = true) :
    ∃ pre line, src = pre ++ '/' :: '/' :: line ∧ SingleLine line := by
  induction h with
  | empty => cases open_
  | @last c cs piece best =>
    have kind := of_decide_eq_true open_
    obtain ⟨rfl,slash⟩ := line_kind.mp kind
    cases cs with
    | nil => cases slash
    | cons s line =>
      cases Option.some.inj slash
      have exact_ := best.split
      simp only [List.append_nil] at exact_
      have valid := best.valid
      rw [kind, ←exact_] at valid
      exact ⟨[], line, rfl, fun c mem => valid c (by simp [mem])⟩
  | more best _ _ ih =>
    obtain ⟨pre,line,eq,valid⟩ := ih open_
    exact ⟨_ ++ pre, line, best.split.trans (by rw [eq,List.append_assoc]), valid⟩

private theorem before_lf (h : SingleLine line) :
    Longest SingleLine (line ++ '\n' :: rest) line ('\n' :: rest) := by
  induction line with
  | nil => exact Run.stop (by simp)
  | cons c cs ih =>
    exact Run.prepend (ih (fun c mem => h c (by simp [mem]))) (h c (by simp))

/-- Inserting one newline after a final line comment resumes on the
    untouched suffix at the start of the next source line. -/
theorem Scan.separate (h : SingleLine line) :
    Scan false path site ('/' :: '/' :: (line ++ '\n' :: tail)) result ↔
      Scan false path (advance site ('/' :: '/' :: (line ++ ['\n']))) tail result := by
  let piece := '/' :: '/' :: line
  have part : SingleLine piece := by simpa [piece, SingleLine, Run] using h
  have lead : Longest ((select false '/' ('/' :: (line ++ '\n' :: tail))).form false '/')
      ('/' :: '/' :: (line ++ '\n' :: tail)) piece ('\n' :: tail) := before_lf part
  have lf : Longest ((select false '\n' tail).form false '\n') ('\n' :: tail) ['\n'] tail := by
    refine ⟨rfl,rfl,?_⟩
    intro w _ _ eq
    change w = ['\n'] at eq
    simp [eq]
  rw [Scan.consume_iff lead (by simp [piece])]
  simp only [Scan.consume_iff lf (by simp)]
  have id_ (r : Except String (List Token)) : r.map ([] ++ ·) = r := by cases r <;> rfl
  change (∃ after, (∃ final, Scan false path (advance (advance site piece) ['\n']) tail final ∧
      after = final.map ([] ++ ·)) ∧ result = after.map ([] ++ ·)) ↔ _
  simp only [id_, ←advance_append]
  simp [piece]

end ViveProofs.Grammar.Lexer
