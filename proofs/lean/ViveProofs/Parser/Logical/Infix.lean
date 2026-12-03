-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Logical.Membership

/-! Infix expressions in logical frames. A normal operator binds
    its right operand at the next tighter level. Membership has level
    four and admits its own three right-hand forms. A comparison at a
    level may occur only once in a given sequence of suffix operators. -/
namespace ViveProofs.Parser
open Vive.Surface

namespace Logical
open Vive.Surface.Parser (operators power)

def level (s : Cursor) := if (token s).text = "in" then 4 else priority (token s).text

private theorem upper (s : Cursor) : level s < 12 := by
  unfold level
  split
  · decide
  · by_cases low : 0 < priority (token s).text
    · have small : ∀ p ∈ precedences, p.2 < 12 := by decide +kernel
      exact small _ (priority_mem low)
    · omega

def Right (child : ExprRule) (lhs : Expr) (s : Cursor) (e : Expr) (t : Cursor) :=
  if (token s).text = "in" then Membership child (token s) lhs (advance s) e t
  else ∃ x, child (level s + 1) (advance s) x t ∧ e = .binary (token s) lhs x

def Fresh (seen : Array Nat) (s : Cursor) := Infix.comparison (level s) → level s ∉ seen

def already (seen : Array Nat) (s : Cursor) :=
  if Infix.comparison (level s) then seen.push (level s) else seen

inductive Tail (child : ExprRule) (min : Nat) : Array Nat → Expr → Cursor → Expr → Cursor → Prop
  | stop (low : level s < min) : Tail child min seen lhs s lhs s
  | more (active : min ≤ level s) (fresh : Fresh seen s) (next : Right child lhs s x u)
      (rest : Tail child min (already seen s) x u e t) : Tail child min seen lhs s e t

private theorem inside (h : Right ReadExpr lhs s x t) : Span (advance s) t := by
  unfold Right at h
  split at h
  · exact forward.membership _ _ _ _ _ (membership_iff.mpr h)
  · obtain ⟨e,read,_⟩ := h
    exact forward.expression _ _ _ _ read

theorem right_lifts (f : Floors child other (advance lo) hi) (lhs) :
    Lifts (Right child lhs) (Right other lhs) lo hi := by
  intro s e t h
  unfold Right at h ⊢
  by_cases mem : (token s).text = "in"
  · simp only [mem,↓reduceIte] at h ⊢
    exact (member_lifts (f 5 (by decide) (by decide)) _ _ h).lead
  · simp only [mem,↓reduceIte] at h ⊢
    obtain ⟨x,read,eq⟩ := h
    exact (f _ (Nat.zero_lt_succ _) (upper s) read).lead.map fun r => ⟨x,r,eq⟩

theorem tail_lifts (f : Floors child other (advance lo) hi) (h : Tail child m seen lhs s x t) :
    Within lo hi s t (Tail other m seen lhs s x t) := by
  induction h with
  | stop low => exact .known .refl (.stop low)
  | more active fresh next _ ih => exact (right_lifts f _ next).seq ih (.more active fresh)

private theorem weight (h : Ranked s.tokens) :
    (if (token s).text = "in" then 4 else power (token s).text) = level s := by
  unfold level
  rw [h.at (s := s)]

private theorem stop (source : Ranked s.tokens) (low : level s < m) :
    Reads (operators true m a seen) s e t ↔ a = e ∧ s = t := by
  rw [operators]
  simp only [reads_bind, reads_peek, and_assoc, exists_and_left, exists_eq_left', Bool.true_and,
    beq_iff_eq, weight source, low, ↓reduceIte, reads_pure]

private theorem more (source : Ranked s.tokens) (active : m ≤ level s) :
    Reads (operators true m a seen) s e t ↔ Fresh seen s ∧ ∃ x u,
      Right ReadExpr a s x u ∧ Reads (operators true m x (already seen s)) u e t := by
  rw [operators]
  simp only [reads_bind, reads_peek, and_assoc, exists_and_left, exists_eq_left', Bool.true_and,
    beq_iff_eq, weight source, Nat.not_lt.mpr active, ↓reduceIte, pure_bind]
  by_cases cmp : Infix.comparison (level s) = true <;> by_cases hit : level s ∈ seen
  all_goals by_cases mem : (token s).text = "in"
  all_goals simp_all [Fresh,already,Infix.comparison,Right,ReadExpr,membership_iff,and_assoc,exists_and_left]
  all_goals
    constructor
    · rintro ⟨x,u,value,rest⟩; exact ⟨_,u,⟨x,value,rfl⟩,rest⟩
    · rintro ⟨_,u,⟨x,value,rfl⟩,rest⟩; exact ⟨x,u,value,rest⟩

private theorem sound (source : Ranked s.tokens) (read : Reads (operators true m a seen) s e t) :
    Tail ReadExpr m seen a s e t := by
  by_cases low : level s < m
  · obtain ⟨rfl,rfl⟩ := (stop source low).mp read
    exact .stop low
  have active := Nat.le_of_not_gt low
  obtain ⟨fresh,x,u,next,tail⟩ := (more source active).mp read
  have span := inside next
  have step : s.pos < u.pos := span.forward
  have same : u.tokens = s.tokens := span.tokens
  have end_ := (forward.operators _ _ _ _ _ _ _ tail).forward
  exact .more active fresh next (sound (same.symm ▸ source) tail)
termination_by t.pos - s.pos
decreasing_by omega

private theorem complete (h : Tail ReadExpr m seen a s e t) (source : Ranked s.tokens) :
    Reads (operators true m a seen) s e t := by
  induction h with
  | stop low => exact (stop source low).mpr ⟨rfl,rfl⟩
  | more high fresh node _ ih =>
    have same := (Span.advance.trans (inside node)).tokens
    exact (more source high).mpr ⟨fresh,_,_,node,ih (same.symm ▸ source)⟩

theorem operators_iff (source : Ranked s.tokens) :
    Reads (operators true m a seen) s e t ↔ Tail ReadExpr m seen a s e t :=
  ⟨sound source,fun h => complete h source⟩

end Logical
end ViveProofs.Parser
