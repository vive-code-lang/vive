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

def put (vars : Vars) (s : C.Views.Slots) (dst : Option C.Scalar.Place) (value : UInt64) :=
  match dst with
  | none => some s
  | some p => C.Views.putWord vars s p value

private theorem stored {op : C.Scalar.Binary} {value : UInt64} (dst : Option C.Scalar.Place)
    (eval : C.Scalar.binary op (Words.number a) (Words.number b) = some (Words.number value)) :
    C.Views.Division.store vars c op (Words.number a) (Words.number b) dst = put vars c dst value := by
  cases dst <;> simp [put,C.Views.Division.store,eval,read]

variable (left : WordVal (C.Views.lookup vars c) t.left a) (right : WordVal (C.Views.lookup vars c) t.right b)
include left right

theorem refuses (zero : b = 0) (test_ : t.zero = some fail) : t.step vars c = some (fail,c) := by
  simp only [C.Views.Division.step,operand left,operand right,Option.bind_eq_bind,Option.some_bind,test_]
  rw [zero]
  rfl

theorem writes (nonzero : b ≠ 0)
    (x : put vars c t.quotient (a/b) = some mid) (y : put vars mid t.remainder (a%b) = some final) :
    t.step vars c = some (t.finish,final) := by
  have nz : (Words.number b).val ≠ 0 := by
    intro eq
    apply nonzero
    apply UInt64.toNat_inj.mp
    change (b.toNat : Int) = 0 at eq
    change b.toNat = 0
    omega
  simp only [C.Views.Division.step,operand left,operand right,Option.bind_eq_bind,Option.some_bind]
  cases t.zero <;> simp only [beq_iff_eq,if_neg nz,stored _ (quotient nonzero),
    stored _ (remainder nonzero),Option.bind_eq_bind,Option.some_bind,x,y] <;> rfl

end ViveProofs.Renderer.Views.Division
