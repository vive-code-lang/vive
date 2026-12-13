-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Logical.Infix

/-! Logical expression dispatch. An ownership operator
    before a place takes a single tightly bound operand. In the other
    forms the reader assembles a primary and its postfixes and then
    continues at the requested infix level. -/
namespace ViveProofs.Parser
open Vive.Surface

namespace Logical

def ownership (s : Cursor) : Bool :=
  let word := (token s).text
  let next := (token s 1).text
  (word == "&" && next != "(") || ((word == "edit" || word == "move") && transferOperand next)

def Layer (child : ExprRule) (body : BlockRule) (m : Nat) (s : Cursor) (e : Expr) (t : Cursor) (score := level) :=
  if ownership s then ∃ x, child 12 (advance s) x t ∧ e = .unary (token s) x
  else ∃ x u, Atom child body s x u ∧ ChainAt score child m false x u e t

theorem layer_lifts (f : Substitution child other body body' lo hi) (m) :
    Lifts (Layer child body m) (Layer other body' m) lo hi := by
  intro s e t h
  unfold Layer at h ⊢
  by_cases own : ownership s = true
  · simp only [own,Bool.false_eq_true,↓reduceIte] at h ⊢
    obtain ⟨x,read,eq⟩ := h
    exact (f.operand read).lead.map fun v => ⟨x,v,eq⟩
  · simp only [own,Bool.false_eq_true,↓reduceIte] at h ⊢
    obtain ⟨x,u,base,rest⟩ := h
    exact (atom_lifts f base).seq (tail_lifts f.floors rest) fun term path => ⟨x,u,term,path⟩

private theorem head_span (h : Head ReadExpr (Reads block) w s x t) : Span s t :=
  forward.primary _ _ _ _ _ _ (head_iff.mpr h)

private theorem suffix_span (h : Suffix true ReadExpr x s y t) : Span s t :=
  forward.postfixes true _ _ _ _ (postfix_iff.mpr h)

theorem layerAt_iff (logical : s.logicalFrame = true) (source : Weighs score s.tokens) :
    ReadExpr m s e t ↔ Layer ReadExpr (Reads block) m s e t score := by
  rw [ReadExpr,expression]
  simp only [reads_bind,reads_get,reads_peek,reads_peekAt,and_assoc,exists_and_left,exists_eq_left',logical,
    Bool.true_and]
  unfold Layer
  by_cases own : ownership s = true
  all_goals simp only [ownership,accessPrefix,transferWord,keyword] at own ⊢
  all_goals simp only [own,Bool.false_eq_true,↓reduceIte]
  · simp [reads_bind,reads_discard,ReadExpr,and_assoc,exists_and_left,eq_comm]
  · simp only [reads_bind,head_iff,postfix_iff,pure_bind]
    constructor
    · rintro ⟨x,u,first,y,v,next,rest⟩
      have same := ((head_span first).trans (suffix_span next)).tokens
      exact ⟨y,v,⟨x,u,first,next⟩,(operatorsAt_iff (same.symm ▸ source)).mp rest⟩
    · rintro ⟨y,v,⟨x,u,first,next⟩,rest⟩
      have same := ((head_span first).trans (suffix_span next)).tokens
      exact ⟨x,u,first,y,v,next,(operatorsAt_iff (same.symm ▸ source)).mpr rest⟩

theorem layer_iff (logical : s.logicalFrame = true) (source : Ranked s.tokens) :
    ReadExpr m s e t ↔ Layer ReadExpr (Reads block) m s e t :=
  layerAt_iff logical (rankedWeight source)

end Logical
end ViveProofs.Parser
