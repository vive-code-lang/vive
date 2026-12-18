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

def Layer (child : ExprRule) (m : Nat) (s : Cursor) (e : Expr) (t : Cursor) :=
  if ownership s then (token s).lexical ∧ ∃ x, child 12 (advance s) x t ∧ e = .unary (token s) x
  else ∃ x u, Atom child s x u ∧ Tail child m false x u e t

theorem layer_lifts (f : Substitution child other lo hi) (m) :
    Lifts (Layer child m) (Layer other m) lo hi := by
  intro s e t h
  unfold Layer at h ⊢
  by_cases own : ownership s = true
  · simp only [own,Bool.false_eq_true,↓reduceIte] at h ⊢
    obtain ⟨op,x,read,eq⟩ := h
    exact (f 12 read).lead.map fun v => ⟨op,x,v,eq⟩
  · simp only [own,Bool.false_eq_true,↓reduceIte] at h ⊢
    obtain ⟨x,u,base,rest⟩ := h
    exact (atom_lifts f base).seq (tail_lifts f rest) fun term path => ⟨x,u,term,path⟩

theorem layer_iff : ReadExpr m s e t ↔ Layer ReadExpr m s e t := by
  rw [ReadExpr,expression]
  simp only [reads_bind,reads_peek,reads_peekAt,and_assoc,exists_and_left,exists_eq_left']
  unfold Layer
  by_cases own : ownership s = true
  all_goals simp only [ownership,accessPrefix,transferWord,keyword] at own ⊢
  all_goals simp only [own,Bool.false_eq_true,↓reduceIte]
  · simp [reads_bind,reads_discard,ReadExpr,and_assoc,exists_and_left] <;> simp only [eq_comm] <;> simp
  · simp only [reads_bind,head_iff,postfix_iff,pure_bind]
    constructor
    · rintro ⟨x,u,first,y,v,next,rest⟩
      exact ⟨y,v,⟨x,u,first,next⟩,operators_iff.mp rest⟩
    · rintro ⟨y,v,⟨x,u,first,next⟩,rest⟩
      exact ⟨x,u,first,y,v,next,operators_iff.mpr rest⟩

end Logical
end ViveProofs.Parser
