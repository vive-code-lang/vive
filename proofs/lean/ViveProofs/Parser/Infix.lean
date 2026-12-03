-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.State

/-! S-EXPR-001. In a binary expression, each child binds more tightly
    than its parent. The left child may have the same power at a
    left-associative level. Comparisons require a stricter left child.
    A complete expression stops at the first token below its floor. -/

namespace ViveProofs.Parser.Infix
open Vive.Surface
open Vive.Surface.Parser (power primary operators)

def rank (s : Cursor) := power (token s).text

def comparison (p : Nat) : Bool := p == 3 || p == 4

/-- A prefix and its postfixes, treated as a single term when grouping
    binary operators. Parentheses make the grouped expression a fresh term. -/
def Operand (s : Cursor) (value : Expr) (t : Cursor) : Prop :=
  let tok := token s
  ∃ e u, Reads (primary tok false (if s.hasPlace tok.text then "" else tok.text)) s e u ∧
    Reads (Vive.Surface.Parser.postfix e) u value t

theorem Operand.span (h : Operand s e t) : Span s t := by
  obtain ⟨_, _, first, post⟩ := h
  exact (forward.primary _ _ _ _ _ _ first).trans (forward.postfixes _ _ _ _ post)

/-- Binary ASTs whose children obey the precedence and grouping rule.
    Each operator is the located token between its two operands. -/
inductive Form (term : Cursor → Expr → Cursor → Prop) : Cursor → Nat → Expr → Cursor → Prop
  | term (read : term s e t) : Form term s 12 e t
  | binary (left : Form term s l a mid) (right : Form term (advance mid) r b t)
      (op : 0 < rank mid) (lhs : rank mid ≤ l) (rhs : rank mid < r)
      (strict : comparison (rank mid) → rank mid < l) :
      Form term s (rank mid) (.binary (token mid) a b) t

theorem Form.span (f : Form Operand s l e t) : Span s t := by
  induction f with
  | term h => exact h.span
  | binary _ _ _ _ _ _ left right => exact (left.trans .advance).trans right

private theorem power_max (s : String) : power s ≤ 11 := by
  unfold power
  repeat' split <;> try decide

theorem rank_max (s : Cursor) : rank s ≤ 11 := power_max _

private def seenAt (seen : Array Nat) (p : Nat) :=
  if comparison p then seen.push p else seen

private theorem start (ordinary : s.logicalFrame = false) :
    Reads (expression m) s e t ↔
      ∃ a u, Operand s a u ∧ Reads (operators false m a #[]) u e t := by
  rw [expression]
  simp only [reads_bind, reads_get, reads_peek, reads_peekAt, and_assoc, exists_and_left, exists_eq_left',
    ordinary, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind]
  constructor
  · rintro ⟨a, u, primary, b, v, postfix_, tail⟩
    exact ⟨b, v, ⟨a, u, primary, postfix_⟩, tail⟩
  · rintro ⟨b, v, ⟨a, u, primary, postfix_⟩, tail⟩
    exact ⟨a, u, primary, b, v, postfix_, tail⟩

private theorem stop (boundary : rank s < m) :
    Reads (operators false m a seen) s e t ↔ a = e ∧ s = t := by
  rw [operators]
  unfold rank at boundary
  simp only [reads_bind, reads_peek, and_assoc, exists_and_left, exists_eq_left', Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, boundary, reads_pure]

@[local simp] private theorem discard_iff : Reads (discard take) s x t ↔ advance s = t := by
  cases x
  simp

private theorem more (present : m ≤ rank s) :
    Reads (operators false m a seen) s e t ↔
      (comparison (rank s) → seen.contains (rank s) = false) ∧ ∃ b u,
        Reads (expression (rank s + 1)) (advance s) b u ∧
          Reads (operators false m (.binary (token s) a b) (seenAt seen (rank s))) u e t := by
  have high : ¬ power (token s).text < m := Nat.not_lt.mpr present
  rw [operators]
  simp only [reads_bind, reads_peek, and_assoc, exists_and_left, exists_eq_left', Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, high, pure_bind]
  by_cases cmp : comparison (rank s) = true <;> by_cases old : seen.contains (rank s) = true
  all_goals simp_all [rank, comparison, seenAt]

private theorem seen_now (cmp : comparison p) : (seenAt seen p).contains p := by
  simp [seenAt, cmp]

mutual
  theorem expression_sound (ordinary : s.logicalFrame = false) (positive : 0 < m) (upper : m ≤ 12)
      (read : Reads (expression m) s e t) : ∃ p, Form Operand s p e t ∧ m ≤ p ∧ rank t < m := by
    obtain ⟨head, u, base, rest⟩ := (start ordinary).mp read
    have advanced := base.span.forward
    have same : u.logicalFrame = false := base.span.logical.trans ordinary
    exact suffix_sound (.term base) same positive upper (by have h := rank_max u; omega)
      (by simp [comparison]) rest
  termination_by 2 * (t.pos - s.pos) + 1
  decreasing_by omega

  private theorem suffix_sound (base : Form Operand first p lhs s) (ordinary : s.logicalFrame = false)
      (positive : 0 < m) (upper : m ≤ p) (next_ : rank s ≤ p)
      (current : comparison p → seen.contains p) (read : Reads (operators false m lhs seen) s e t) :
      ∃ q, Form Operand first q e t ∧ m ≤ q ∧ rank t < m := by
    by_cases end_ : rank s < m
    · obtain ⟨rfl, rfl⟩ := (stop end_).mp read
      exact ⟨_, base, upper, end_⟩
    have allowed : m ≤ rank s := by omega
    obtain ⟨fresh, b, u, right, rest⟩ := (more allowed).mp read
    have moved := forward.expression _ _ _ _ right
    have atRight : s.pos < u.pos := moved.forward
    have afterRight := (forward.operators _ _ _ _ _ _ _ rest).forward
    obtain ⟨r, branch, min_, low⟩ := expression_sound (s := advance s) ordinary (by omega)
      (by have h := rank_max s; omega) right
    have assembled : Form Operand first (rank s) (.binary (token s) lhs b) u :=
      .binary base branch (by omega) next_ (by omega) (by
        intro cmp
        by_cases last : p = rank s
        · rw [last] at current
          have no := fresh cmp
          rw [current cmp] at no
          cases no
        · omega)
    exact suffix_sound assembled (moved.logical.trans ordinary) positive allowed (by omega) seen_now rest
  termination_by 2 * (t.pos - s.pos)
  decreasing_by
    all_goals simp only [advance] at *
    all_goals omega
end

private def AtLeast (p : Nat) (seen : Array Nat) := ∀ q ∈ seen, p ≤ q

private theorem AtLeast.push (bound : AtLeast l seen) (new_ : p ≤ l) :
    AtLeast p (seenAt seen p) := by
  intro q hit
  unfold seenAt at hit
  split at hit
  · rcases Array.mem_push.mp hit with earlier | rfl
    · exact Nat.le_trans new_ (bound q earlier)
    · exact Nat.le_refl _
  · exact Nat.le_trans new_ (bound q hit)

/-- Resume a partial tree at its first unconsumed token, with any
    lower-precedence continuation. Previously seen comparisons bind
    at least as tightly as its root. -/
private theorem Form.resume (tree : Form Operand s p e t) (ordinary : s.logicalFrame = false)
    (low : m ≤ p) (next_ : rank t ≤ p) :
    ∃ seen, AtLeast p seen ∧ ∀ y u, Reads (operators false m e seen) t y u → Reads (expression m) s y u := by
  induction tree generalizing m with
  | term h =>
    exact ⟨#[], by simp [AtLeast], fun _ _ rest => (start ordinary).mpr ⟨_, _, h, rest⟩⟩
  | @binary s l a mid r b t left right pos lhs rhs strict ihLeft ihRight =>
    obtain ⟨seen, seenBound, resume⟩ := ihLeft ordinary (Nat.le_trans low lhs) lhs
    have ordinary_ : (advance mid).logicalFrame = false := left.span.logical.trans ordinary
    obtain ⟨seenRight, _, parseRight⟩ := ihRight ordinary_ (Nat.succ_le_of_lt rhs) (by omega)
    have value := parseRight b t ((stop (Nat.lt_succ_of_le next_)).mpr ⟨rfl, rfl⟩)
    have fresh : comparison (rank mid) → seen.contains (rank mid) = false := by
      intro cmp
      have lower := strict cmp
      by_cases hit : seen.contains (rank mid) = true
      · have old := seenBound _ (by simpa using hit)
        omega
      · exact Bool.eq_false_iff.mpr hit
    refine ⟨seenAt seen (rank mid), seenBound.push lhs, ?_⟩
    intro y u rest
    exact resume y u ((more low).mpr ⟨fresh, b, t, value, rest⟩)

/-- The grouping rules determine exactly the result and ending cursor
    of the production value expression parser, at every floor it uses. -/
theorem expression_iff (ordinary : s.logicalFrame = false) (positive : 0 < m) (upper : m ≤ 12) :
    Reads (expression m) s e t ↔ ∃ p, Form Operand s p e t ∧ m ≤ p ∧ rank t < m := by
  refine ⟨expression_sound ordinary positive upper, ?_⟩
  rintro ⟨p, tree, low, boundary⟩
  obtain ⟨_, _, resume⟩ := tree.resume ordinary low (by omega)
  exact resume e t ((stop boundary).mpr ⟨rfl, rfl⟩)

/-- At the top level the next token lies outside the binary operators. -/
theorem parse_iff (ordinary : s.logicalFrame = false) :
    Pass.finish (expression 1) s = .ok (e,t) ↔ ∃ p, Form Operand s p e t ∧ rank t = 0 := by
  rw [finish_iff, expression_iff ordinary (by decide) (by decide)]
  constructor
  · rintro ⟨p, tree, _, end_⟩
    exact ⟨p, tree, by omega⟩
  · rintro ⟨p, tree, end_⟩
    exact ⟨p, tree, by cases tree <;> omega, by omega⟩

end ViveProofs.Parser.Infix
