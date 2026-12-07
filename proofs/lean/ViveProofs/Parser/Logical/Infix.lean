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

def weight (s : Cursor) := if (token s).text = "in" then 4 else power (token s).text

/-- Literal operators have their published precedence. Expansion can
    also supply tokens directly, using the parser's raw weights. -/
def Weighs (score : Cursor → Nat) (tokens : Array Token) :=
  ∀ c : Cursor, c.tokens = tokens → weight c = score c

private theorem Weighs.at (h : Weighs score s.tokens) :
    (if (token s).text = "in" then 4 else power (token s).text) = score s := h s rfl

theorem rankedWeight (h : Ranked ts) : Weighs level ts := by
  intro c eq
  unfold weight level
  have hs : Ranked c.tokens := eq.symm ▸ h
  rw [hs.at (s:=c)]

def Right (child : ExprRule) (lhs : Expr) (s : Cursor) (e : Expr) (t : Cursor) (score := level) :=
  if (token s).text = "in" then Membership child (token s) lhs (advance s) e t
  else ∃ x, child (score s + 1) (advance s) x t ∧ e = .binary (token s) lhs x

def Fresh (seen : Array Nat) (s : Cursor) (score := level) := Infix.comparison (score s) → score s ∉ seen

def already (seen : Array Nat) (s : Cursor) (score := level) :=
  if Infix.comparison (score s) then seen.push (score s) else seen

inductive ChainAt (score : Cursor → Nat) (child : ExprRule) (min : Nat) : Array Nat → Expr → Cursor → Expr → Cursor → Prop
  | stop (low : score s < min) : ChainAt score child min seen lhs s lhs s
  | more (active : min ≤ score s) (fresh : Fresh seen s score) (next : Right child lhs s x u score)
      (rest : ChainAt score child min (already seen s score) x u e t) : ChainAt score child min seen lhs s e t

abbrev Tail := ChainAt level

private theorem inside (h : Right ReadExpr lhs s x t score) : Span (advance s) t := by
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

private theorem stop (source : Weighs score s.tokens) (low : score s < m) :
    Reads (operators true m a seen) s e t ↔ a = e ∧ s = t := by
  rw [operators]
  simp only [reads_bind, reads_peek, and_assoc, exists_and_left, exists_eq_left', Bool.true_and,
    beq_iff_eq, source.at, low, ↓reduceIte, reads_pure]

private theorem more (source : Weighs score s.tokens) (active : m ≤ score s) :
    Reads (operators true m a seen) s e t ↔ Fresh seen s score ∧ ∃ x u,
      Right ReadExpr a s x u score ∧ Reads (operators true m x (already seen s score)) u e t := by
  rw [operators]
  simp only [reads_bind, reads_peek, and_assoc, exists_and_left, exists_eq_left', Bool.true_and,
    beq_iff_eq, source.at, Nat.not_lt.mpr active, ↓reduceIte, pure_bind]
  by_cases cmp : Infix.comparison (score s) = true <;> by_cases hit : score s ∈ seen
  all_goals by_cases mem : (token s).text = "in"
  all_goals simp_all [Fresh,already,Infix.comparison,Right,ReadExpr,membership_iff,and_assoc,exists_and_left]
  all_goals
    constructor
    · rintro ⟨x,u,value,rest⟩; exact ⟨_,u,⟨x,value,rfl⟩,rest⟩
    · rintro ⟨_,u,⟨x,value,rfl⟩,rest⟩; exact ⟨x,u,value,rest⟩

private theorem sound (source : Weighs score s.tokens) (read : Reads (operators true m a seen) s e t) :
    ChainAt score ReadExpr m seen a s e t := by
  by_cases low : score s < m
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

private theorem complete (h : ChainAt score ReadExpr m seen a s e t) (source : Weighs score s.tokens) :
    Reads (operators true m a seen) s e t := by
  induction h with
  | stop low => exact (stop source low).mpr ⟨rfl,rfl⟩
  | more high fresh node _ ih =>
    have same := (Span.advance.trans (inside node)).tokens
    exact (more source high).mpr ⟨fresh,_,_,node,ih (same.symm ▸ source)⟩

theorem operatorsAt_iff (source : Weighs score s.tokens) :
    Reads (operators true m a seen) s e t ↔ ChainAt score ReadExpr m seen a s e t :=
  ⟨sound source,fun h => complete h source⟩

theorem operators_iff (source : Ranked s.tokens) :
    Reads (operators true m a seen) s e t ↔ Tail ReadExpr m seen a s e t :=
  operatorsAt_iff (rankedWeight source)

end Logical
end ViveProofs.Parser
