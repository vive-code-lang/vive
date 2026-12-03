-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Rotation.Result

/-! The compiler decides each constant test. Whatever its answers, the
    guard evaluates to the indicated Boolean with C short circuiting. -/
namespace ViveProofs.Renderer.Rotation.Guard
open Vive.Core.IR (WordWidth)
open Vive.C.Scalar (Expr Store Address Lookup Number truth Helpers binary)
open Vive.C.Scalar.Rotation (prelude Prelude steps above state int enabled)
open Setup (num distance high)
open Unsigned (ty)
variable {g : Lookup} {a b : Expr} {helpers : Helpers} {w : WordWidth}

def decision (w : WordWidth) (left native_ : Bool) (x n : UInt64) (known : Expr → Bool) :=
  known (.binary .gt steps (int w.bits)) &&
    (decide (distance w left n > w.bits) || known above && (native_ || high w x == 0 || known steps))

private def Tests (g : Lookup) (h : Helpers) (e : Expr) (v : Bool) := e.eval g h = some (truth v)

private theorem conj (lhs : Tests g helpers a p) (rhs : Tests g helpers b q) :
    Tests g helpers (.andAlso a b) (p && q) := by
  unfold Tests at *
  cases p <;> cases q <;> simp [Expr.eval,lhs,rhs,truth]

private theorem disj (lhs : Tests g helpers a p) (rhs : Tests g helpers b q) :
    Tests g helpers (.orElse a b) (p || q) := by
  unfold Tests at *
  cases p <;> cases q <;> simp [Expr.eval,lhs,rhs,truth]

private theorem const (a : Expr) : Tests g helpers (.compileTime a) (helpers.known a) := rfl

private theorem flag (b : Bool) : Tests g helpers (int (if b then 1 else 0)) b := by cases b <;> rfl

private theorem outside (small : w ≠ .u64) (cnt : steps.eval g helpers = some (num .u32 n)) (ok : n < 64) :
    Tests g helpers (.binary .gt steps (int w.bits)) (n > w.bits) := by
  have iw : (int w.bits).eval g helpers = some ⟨.int,(w.bits : Int)⟩ := Counts.width (g := g) small
  unfold Tests
  rw [Expr.eval,cnt,iw]
  change some (truth ((ty .u32).convert n > (ty .u32).convert w.bits)) = _
  have bound := Unsigned.limit small
  rw [Unsigned.convert (Setup.narrow _ ok),Unsigned.convert (Setup.narrow w.bits (by omega))]
  simp

private theorem zero (val : above.eval g helpers = some (num .u64 n)) (ok : Unsigned.Fits .u64 n) :
    Tests g helpers (.binary .eq above (int 0)) (n == 0) := by
  have iz : (int 0).eval g helpers = some ⟨.int,0⟩ := rfl
  unfold Tests
  rw [Expr.eval,val,iz]
  change some (truth ((ty .u64).convert n == 0)) = _
  rw [Unsigned.convert ok]; cases n <;> rfl

theorem chosen (small : w ≠ .u64) :
    (prelude w left native_ a b).testAt s addr (Setup.initial w left x n) known =
      some (decision w left native_ x n known) := by
  let get := (state s (Setup.initial w left x n)).lookup addr
  let helpers := { Helpers.specified with known }
  have cnt : steps.eval get helpers = some (num .u32 (distance w left n)) := rfl
  have upper : above.eval get helpers = some (num .u64 (high w x)) := rfl
  have big := outside small cnt (Setup.dist w left n)
  have clear_ := zero upper (Setup.fit_high w x)
  have ok := disj (disj (flag native_) clear_) (const steps)
  have test : Tests get helpers (prelude w left native_ a b).test (decision w left native_ x n known) :=
    conj (const _) (disj big (conj (const _) ok))
  unfold Prelude.testAt Tests at *
  rw [test]
  cases decision w left native_ x n known <;> rfl

end ViveProofs.Renderer.Rotation.Guard
