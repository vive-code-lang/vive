-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Division
import ViveProofs.Renderer.Words.Division
import ViveProofs.Renderer.Views.Storage

/-! The C quotient and remainder use immutable snapshots of the
    original operands. A failing zero test leaves all slots intact. -/
namespace ViveProofs.Renderer.Views.Division
open Vive Core Reference
open C.Views (Vars)
open C.Scalar
open Renderer.Workers
open CType (wordWidth)
variable {small : Bool}
open Words.Division (sized snapshot_fit results)
variable {vars : Vars} {t : C.Views.Division} {a b : UInt64} {c : C.Views.Slots}

private theorem operand {get : C.Scalar.Lookup} {e : C.Scalar.Expr} {n : UInt64} (value : WordVal get e n)
    (bound : small → n.toNat < 2^32) :
    (C.Scalar.Expr.cast (wordWidth small) e).eval get = some (sized small n) := by
  have eq := Renderer.eval_cast value (wordWidth small)
  rw [convert_id (snapshot_fit n bound)] at eq
  exact eq

private theorem read (n : UInt64) : C.Views.toWord (sized small n) = n := by
  simp [C.Views.toWord,sized,Workers.word_cast]

def put (vars : Vars) (s : C.Views.Slots) (dst : Option C.Scalar.Place) (value : UInt64) :=
  match dst with
  | none => some s
  | some p => C.Views.putWord vars s p value

private theorem stored {op : C.Scalar.Binary} {value : UInt64} (dst : Option C.Scalar.Place)
    (eval : C.Scalar.binary op (sized small a) (sized small b) = some (sized small value)) :
    C.Views.Division.store vars c op (sized small a) (sized small b) dst = put vars c dst value := by
  cases dst <;> simp [put,C.Views.Division.store,eval,read]

variable (left : WordVal (C.Views.lookup vars c) t.left a) (right : WordVal (C.Views.lookup vars c) t.right b)
variable (fitsLeft : t.narrow → a.toNat < 2^32) (fitsRight : t.narrow → b.toNat < 2^32)
include left right fitsLeft fitsRight

theorem refuses (zero : b = 0) (test_ : t.zero = some fail) : t.step vars c = some (fail,c) := by
  simp only [C.Views.Division.step,operand left fitsLeft,operand right fitsRight,Option.bind_eq_bind,Option.some_bind,test_]
  rw [zero]
  rfl

theorem writes (nonzero : b ≠ 0)
    (x : put vars c t.quotient (a/b) = some mid) (y : put vars mid t.remainder (a%b) = some final) :
    t.step vars c = some (t.finish,final) := by
  have nz : (sized t.narrow b).val ≠ 0 := by
    intro eq
    apply nonzero
    apply UInt64.toNat_inj.mp
    change (b.toNat : Int) = 0 at eq
    change b.toNat = 0
    omega
  simp only [C.Views.Division.step,operand left fitsLeft,operand right fitsRight,Option.bind_eq_bind,Option.some_bind]
  obtain ⟨div,rem⟩ := results fitsLeft fitsRight nonzero
  cases t.zero <;> simp only [beq_iff_eq,if_neg nz,stored _ div,
    stored _ rem,Option.bind_eq_bind,Option.some_bind,x,y] <;> rfl

end ViveProofs.Renderer.Views.Division
