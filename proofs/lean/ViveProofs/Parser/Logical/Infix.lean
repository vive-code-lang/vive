-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Logical.Membership

/-! Infix expressions in logical frames. A normal operator binds
    its right operand at the next tighter level. Membership has level
    four and admits its own three right-hand forms. A comparison cannot
    follow another comparison in the same sequence of suffix operators. -/
namespace ViveProofs.Parser
open Vive.Surface

namespace Logical
open Vive.Surface.Parser (operators power)

def level (s : Cursor) := if (token s).text = "in" then 4 else priority (token s).text

private theorem read_level (s : Cursor) :
    (if (token s).text = "in" then 4 else power (token s).text) = level s := by
  simp only [power_priority,level]

def Right (child : ExprRule) (lhs : Expr) (s : Cursor) (e : Expr) (t : Cursor) :=
  if (token s).text = "in" then Membership child (token s) lhs (advance s) e t
  else ∃ x, child (level s + 1) (advance s) x t ∧ e = .binary (token s) lhs x

def Fresh (seen : Bool) (s : Cursor) :=
  ((token s).text == "-" && ((token s).part matches .assembled ..)) = false ∧
    (Infix.comparison (level s) → seen = false)

inductive Tail (child : ExprRule) (min : Nat) : Bool → Expr → Cursor → Expr → Cursor → Prop
  | stop (low : level s < min) : Tail child min seen lhs s lhs s
  | more (active : min ≤ level s) (fresh : Fresh seen s) (next : Right child lhs s x u)
      (rest : Tail child min (Infix.comparison (level s)) x u e t) : Tail child min seen lhs s e t

private theorem inside (h : Right ReadExpr lhs s x t) : Span (advance s) t := by
  unfold Right at h
  split at h
  · exact forward.membership _ _ _ _ _ (membership_iff.mpr h)
  · obtain ⟨e,read,_⟩ := h
    exact forward.expression _ _ _ _ read

theorem right_lifts (f : Substitution child other lo hi) (lhs) :
    Lifts (Right child lhs) (Right other lhs) lo hi := by
  intro s e t h
  unfold Right at h ⊢
  by_cases mem : (token s).text = "in"
  · simp only [mem,↓reduceIte] at h ⊢
    exact (member_lifts (f 5) _ _ h).lead
  · simp only [mem,↓reduceIte] at h ⊢
    obtain ⟨x,read,eq⟩ := h
    exact (f _ read).lead.map fun r => ⟨x,r,eq⟩

theorem tail_lifts (f : Substitution child other lo hi) (h : Tail child m seen lhs s x t) :
    Within lo hi s t (Tail other m seen lhs s x t) := by
  induction h with
  | stop low => exact .known .refl (.stop low)
  | more active fresh next _ ih => exact (right_lifts f _ next).seq ih (.more active fresh)

private theorem stop (low : level s < m) :
    Reads (operators m a seen) s e t ↔ a = e ∧ s = t := by
  rw [operators]
  simp only [reads_bind, reads_peek, and_assoc, exists_and_left, exists_eq_left', Bool.true_and,
    beq_iff_eq, read_level, low, ↓reduceIte, reads_pure]

private theorem more (active : m ≤ level s) :
    Reads (operators m a seen) s e t ↔ Fresh seen s ∧ ∃ x u,
      Right ReadExpr a s x u ∧ Reads (operators m x (Infix.comparison (level s))) u e t := by
  rw [operators]
  simp only [reads_bind, reads_peek, and_assoc, exists_and_left, exists_eq_left', Bool.true_and,
    beq_iff_eq, read_level, Nat.not_lt.mpr active, ↓reduceIte, pure_bind]
  change Reads (if ((token s).text == "-" && ((token s).part matches .assembled ..)) then _ else _) s e t ↔ _
  by_cases joined : ((token s).text == "-" && ((token s).part matches .assembled ..)) = true
  · rw [if_pos joined]
    simp [Fresh,joined]
  rw [if_neg joined]
  simp only [Fresh,joined,true_and]
  by_cases cmp : Infix.comparison (level s) = true <;> cases seen
  all_goals by_cases mem : (token s).text = "in"
  all_goals simp_all [Fresh,Infix.comparison,Right,ReadExpr,membership_iff,and_assoc,exists_and_left]
  all_goals
    constructor
    · rintro ⟨x,u,value,rest⟩; exact ⟨_,u,⟨x,value,rfl⟩,rest⟩
    · rintro ⟨_,u,⟨x,value,rfl⟩,rest⟩; exact ⟨x,u,value,rest⟩

private theorem sound (read : Reads (operators m a seen) s e t) :
    Tail ReadExpr m seen a s e t := by
  by_cases low : level s < m
  · obtain ⟨rfl,rfl⟩ := (stop low).mp read
    exact .stop low
  have active := Nat.le_of_not_gt low
  obtain ⟨fresh,x,u,next,tail⟩ := (more active).mp read
  have span := inside next
  have step : s.pos < u.pos := span.forward
  have end_ := (forward.operators _ _ _ _ _ _ tail).forward
  exact .more active fresh next (sound tail)
termination_by t.pos - s.pos
decreasing_by omega

private theorem complete (h : Tail ReadExpr m seen a s e t) :
    Reads (operators m a seen) s e t := by
  induction h with
  | stop low => exact (stop low).mpr ⟨rfl,rfl⟩
  | more high fresh node _ ih =>
    exact (more high).mpr ⟨fresh,_,_,node,ih⟩

theorem operators_iff : Reads (operators m a seen) s e t ↔ Tail ReadExpr m seen a s e t :=
  ⟨sound,complete⟩

end Logical
end ViveProofs.Parser
