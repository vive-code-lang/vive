-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Tree

/-! Compare located operands, including every token and argument. -/
namespace Vive.Surface.Expr

deriving instance DecidableEq for Token

mutual
  private def equal : Expr → Expr → Bool
    | .literal a x, .literal b y => a == b && x == y
    | .boolean a x, .boolean b y => a == b && x == y
    | .name a, .name b => a == b
    | .unary a x, .unary b y | .propagate a x, .propagate b y
    | .awaitTask a x, .awaitTask b y => a == b && equal x y
    | .binary a s x, .binary b t y => a == b && equal s t && equal x y
    | .field x a, .field y b => a == b && equal x y
    | .index s a x, .index t b y => a == b && equal s t && equal x y
    | .window s a i x, .window t b j y => a == b && equal s t && equal i j && equal x y
    | .call a xs, .call b ys => a == b && equalArgs xs.toList ys.toList
    | _, _ => false
  termination_by a _ => sizeOf a
  decreasing_by all_goals simp_wf; first | omega | (cases xs; simp; omega)

  private def equalArgs : List Expr → List Expr → Bool
    | [], [] => true
    | x::xs, y::ys => equal x y && equalArgs xs ys
    | _, _ => false
  termination_by xs _ => sizeOf xs
end

private theorem equal_iff (a b : Expr) : equal a b = true ↔ a = b := by
  induction a using Expr.rec
    (motive_2 := fun xs => ∀ ys : Array Expr, equalArgs xs.toList ys.toList = true ↔ xs = ys)
    (motive_3 := fun xs => ∀ ys : List Expr, equalArgs xs ys = true ↔ xs = ys)
    generalizing b
  case mk toList ih ys => cases ys; simp [ih]
  case nil ys => cases ys <;> simp [equalArgs]
  case cons x xs hx hs ys => cases ys <;> simp [equalArgs, hx, hs]
  all_goals cases b <;> simp [equal, and_left_comm, and_comm, and_assoc, *]

instance : DecidableEq Expr :=
  fun a b => withPtrEqDecEq a b fun _ => decidable_of_iff (equal a b = true) (equal_iff a b)

end Vive.Surface.Expr
