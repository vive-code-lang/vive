-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Division
import ViveProofs.Renderer.Words.Division
import ViveProofs.Renderer.Views.Storage

/-! The C quotient and remainder use immutable snapshots of the
    original operands. A failing zero test leaves all slots intact. -/
namespace ViveProofs.Renderer.Views.Division
open Vive Core Reference
open C.Views (Vars)
open Renderer.Workers (WordVal)
open Words.Division (quotient remainder)
variable {vars : Vars} {t : C.Views.Division} {a b : UInt64} {c : C.Views.Slots}

private theorem operand {get : C.Scalar.Lookup} {e : C.Scalar.Expr} {n : UInt64} (value : WordVal get e n) :
    (C.Scalar.Expr.cast .u64 e).eval get = some (Words.number n) := by
  have eq := Renderer.eval_cast value .u64
  rw [Workers.word_cast] at eq
  exact eq

private theorem read (n : UInt64) : C.Views.toWord (Words.number n) = n := by
  simp [C.Views.toWord,Words.number,Workers.word_cast]

variable (left : WordVal (C.Views.lookup vars c) t.left a) (right : WordVal (C.Views.lookup vars c) t.right b)
include left right

theorem refuses (zero : b = 0) (test_ : t.zero = some fail) : t.step vars c = some (fail,c) := by
  simp only [C.Views.Division.step,operand left,operand right,Option.bind_eq_bind,Option.some_bind,test_]
  rw [zero]
  rfl

theorem writes (nonzero : b ≠ 0) (q : t.quotient = some hi) (r : t.remainder = some lo)
    (x : C.Views.putWord vars c hi (a/b) = some mid) (y : C.Views.putWord vars mid lo (a%b) = some final) :
    t.step vars c = some (t.finish,final) := by
  have nz : (Words.number b).val ≠ 0 := by
    intro eq
    apply nonzero
    apply UInt64.toNat_inj.mp
    change (b.toNat : Int) = 0 at eq
    change b.toNat = 0
    omega
  simp only [C.Views.Division.step,operand left,operand right,Option.bind_eq_bind,Option.some_bind]
  cases t.zero <;> simp only [beq_iff_eq,if_neg nz,C.Views.Division.store,q,r,quotient nonzero,
    remainder nonzero,Option.bind_eq_bind,Option.some_bind,read,x,y] <;> rfl

end ViveProofs.Renderer.Views.Division
