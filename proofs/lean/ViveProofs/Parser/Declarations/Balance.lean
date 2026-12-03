-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations.Functions
import ViveProofs.Parser.Cursor

/-! A lookahead for the first balanced closing delimiter. Each
intermediate token changes the nesting depth and precedes the sentinel.
The source cursor itself stays at the opening delimiter. -/
namespace ViveProofs.Parser.Declarations
open Vive.Surface (Token Cursor)
open Vive.Surface.Parser (nextDepth closeAt balancedEnd skipBalanced)

def level (l r x : String) (d : Nat) : Nat :=
  (d + if x = l then 1 else 0) - if x = r then 1 else 0

inductive Limit (l r : String) (ts : Array Token) : Nat → Nat → Nat → Prop
  | close (at_ : i < ts.size) (mark : ts[i].text = r) (outer : level l r ts[i].text d = 0) :
      Limit l r ts i d (i+1)
  | next (at_ : i < ts.size) (go : ts[i].text ≠ r ∨ level l r ts[i].text d ≠ 0)
      (notEof : ts[i].text ≠ "<eof>") (rest : Limit l r ts (i+1) (level l r ts[i].text d) n) :
      Limit l r ts i d n

private theorem level_eq : nextDepth l r x d = level l r x d := by
  by_cases a : x = l <;> by_cases b : x = r <;> simp_all [level, nextDepth]

private theorem sound (read : Reads (closeAt l r ts i d) s n t) : Limit l r ts i d n ∧ s = t := by
  rw [closeAt] at read
  split at read
  next pos =>
    simp only [level_eq, Bool.and_eq_true, beq_iff_eq, pure_bind] at read
    split at read
    next cl =>
      obtain ⟨rfl,rfl⟩ := (reads_pure _).mp read
      exact ⟨.close pos cl.1 cl.2,rfl⟩
    next go =>
      split at read
      next eof => simp at read
      next next_ =>
        obtain ⟨rest,eq⟩ := sound read
        by_cases mark : ts[i].text = r
        · exact ⟨.next pos (.inr (fun zero => go ⟨mark,zero⟩)) next_ rest,eq⟩
        · exact ⟨.next pos (.inl mark) next_ rest,eq⟩
  next => simp at read
termination_by ts.size - i

theorem closeAt_iff : Reads (closeAt l r ts i d) s n t ↔ Limit l r ts i d n ∧ s = t := by
  refine ⟨sound,?_⟩
  rintro ⟨h,rfl⟩
  induction h with
  | close pos mark zero =>
    rw [closeAt]
    simp only [dif_pos pos,level_eq,zero,beq_self_eq_true,Bool.and_true,beq_iff_eq,if_pos mark]
    rfl
  | @next i d n pos go notEof rest ih =>
    have neg : ¬ (ts[i].text = r ∧ level l r ts[i].text d = 0) := by
      intro h; exact go.elim (· h.1) (· h.2)
    rw [closeAt]
    simpa only [dif_pos pos,level_eq,Bool.and_eq_true,beq_iff_eq,if_neg neg,if_neg notEof,pure_bind] using ih

theorem Limit.bounds (p : Limit l r ts i d n) : i < n ∧ n ≤ ts.size := by
  induction p <;> omega

theorem Limit.closing (p : Limit l r ts i d n) : (ts[n-1]?.map (·.text)) = some r := by
  induction p with
  | close pos mark _ => simp [pos,mark]
  | next _ _ _ _ ih => exact ih

def Extent (l r : String) (s : Cursor) (n : Nat) := Limit l r s.tokens s.pos 0 n

theorem balancedEnd_iff : Reads (balancedEnd l r) s n t ↔ Extent l r s n ∧ s = t := by
  simp [balancedEnd,closeAt_iff,Extent,and_assoc,exists_and_left]

theorem skipBalanced_iff {a : Unit} : Reads (skipBalanced l r) s a t ↔
    (token s).text = l ∧ ∃ n, Extent l r s n ∧ {s with pos := n} = t := by
  cases a
  simp [skipBalanced,balancedEnd_iff,reads_ite,and_assoc,exists_and_left]

end ViveProofs.Parser.Declarations
