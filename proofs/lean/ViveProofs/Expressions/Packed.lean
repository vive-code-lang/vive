-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Extension
import ViveProofs.Arithmetic.Packed.Admission

namespace ViveProofs.Expressions
open Vive.Core Vive.Compiler.Correspondence

theorem packed_name (chosen : Expression.Source.packed? c token = some fn) :
    Vive.Surface.Lanes.parse? token = some fn := by
  unfold Expression.Source.packed? at chosen
  split at chosen <;> first | assumption | contradiction | split at chosen <;> first | assumption | contradiction

private theorem packed_fits (h : IR.LaneWidth.ofBits? bits = some w) : bits < 2 ^ 64 := by
  rw [(ViveProofs.Arithmetic.Packed.bits_iff ..).mp h]
  cases w <;> decide

private theorem packed_computes (fn : IR.LaneOp) (w : IR.LaneWidth) (s : Expression.State) (a b : Symbol) :
    Computes s {s with actions := s.actions.push (.binary (.lanes fn w) a b)}
      (.value (s.actions.size + 1) 0) a b (fun x y => some (packedValue fn w x y)) := by
  have same : (fun x y => some (packedValue fn w x y)) =
      fun x y => some (IR.Bin.eval (.lanes fn w) x y) := by
    funext x y
    simp [IR.Bin.eval, packedValue, ← ViveProofs.Arithmetic.Packed.eval_eq]
  rw [same]
  exact binary_computes ..

theorem packed_unary (chosen : Expression.Source.packed? c token = some fn)
    (unary : fn.unary) (width : IR.LaneWidth.ofBits? bits = some w)
    (built : (Expression.expr c (.call token ⟨[a, .literal site bits]⟩)).run s = .ok (sym, st)) :
    ∃ x t, (Expression.expr c a).run s = .ok (x, t) ∧
      Computes t st sym x (.word 0) (fun x y => some (packedValue fn w x y)) := by
  rw [Expression.expr] at built
  have small := packed_fits width
  simp [Expression.expr, small, Expression.invoke, chosen, Expression.packed, IR.LaneOp.arguments,
    unary, Nat.mod_eq_of_lt small, width] at built
  obtain ⟨⟨x,t⟩, left, end_⟩ := Result.bind_ok built
  cases end_
  exact ⟨x, t, left, packed_computes ..⟩

theorem packed_binary (chosen : Expression.Source.packed? c token = some fn)
    (binary : fn.unary = false) (width : IR.LaneWidth.ofBits? bits = some w)
    (built : (Expression.expr c (.call token ⟨[a, b, .literal site bits]⟩)).run s = .ok (sym, st)) :
    ∃ x t y u, (Expression.expr c a).run s = .ok (x, t) ∧ (Expression.expr c b).run t = .ok (y, u) ∧
      Computes u st sym x y (fun x y => some (packedValue fn w x y)) := by
  rw [Expression.expr] at built
  have small := packed_fits width
  simp [Expression.expr, small, Expression.invoke, chosen, Expression.packed, IR.LaneOp.arguments,
    binary, Nat.mod_eq_of_lt small, width] at built
  obtain ⟨⟨x,t⟩, left, end_⟩ := Result.bind_ok built
  obtain ⟨⟨y,u⟩, right, end_⟩ := Result.bind_ok end_
  cases end_
  exact ⟨x, t, y, u, left, right, packed_computes ..⟩

end ViveProofs.Expressions
