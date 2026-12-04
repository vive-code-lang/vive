-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Leaf

/-! Paired numeric and comparison operators have a
    common expression traversal. The final equality
    identifies the operand types on both sides. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (reads_bind)

theorem unseeded (i t a b) : expressionCore (.binary t a b) i = expression (.binary t a b) := by
  rw [expression_none,expressionCore.eq_def,expressionCore.eq_def]

def operandsOf (op : Var → Var → Solve Var) (a b : Expr) : Solve Var := do
  let x ← expression a
  let y ← expression b
  op x y

def SelectedPair (t : Token) (op : Var → Var → Solve Var) :=
  ∀ {q : Problem} {x y r z}, Ready q → x < q.store.size → y < q.store.size → Parser.Reads (op x y) q r z →
    ∀ σ, Model z.store σ → Model q.store σ ∧ σ x = σ y ∧ Wrote q z σ (binaryTail t (σ x) (σ r))

theorem paired (op : SelectedPair t operation) (plain : logic t = false) (l : Reader plan a) (r : Reader plan b)
    (ctx : Conversions.Input plan q) (ok : Parser.Reads (operandsOf operation a b) q v z) : Paints plan q z (.binary t a b) v := by
  obtain ⟨x,_,one,rest⟩ := (reads_bind ..).mp ok
  obtain ⟨y,_,two,last⟩ := (reads_bind ..).mp rest
  have left := l.free ctx one
  have right := r.free (left.next ctx) two
  intro σ m
  obtain ⟨fit,eq,root⟩ := op (right.next (left.next ctx)).ready (right.bound left.slot) right.slot last σ m
  obtain ⟨_,lhs,p⟩ := left.paints σ (right.retain fit)
  obtain ⟨_,rhs,k⟩ := right.paints σ fit
  rw [left.table,←eq] at rhs
  exact ⟨_,.binary lhs rhs (by simp [plain]),(p.then k).then root⟩

end ViveProofs.Inference.Bodies.Occurrences
