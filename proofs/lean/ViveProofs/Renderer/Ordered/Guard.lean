-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.IterationProof
import Vive.C.Scalar.Ordered.Guard
import ViveProofs.Renderer.Words.Algebra

/-! C's conditional converts the inactive int literal zero to uint64_t.
The active subtraction has the mathematical difference as its value.
The resulting word is the exact trip count of the strict unit loop. -/
namespace ViveProofs.Renderer.Ordered
open Vive.C.Scalar Vive.C.Scalar.Ordered
open Renderer.Workers (WordVal word_cast)
open Renderer.Words (number)
variable {get : Lookup} {x y : Expr} {a b : UInt64}

/-- A defined uint64_t operand and its static type. Conditional
expressions use both result types to select the common type. -/
abbrev WordInput (get : Lookup) (x : Expr) (a : UInt64) :=
  x.type get = some .u64 ∧ WordVal get x a

theorem word_sub_type (left : x.type get = some .u64) (right : y.type get = some .u64) :
    (Expr.binary .sub x y).type get = some .u64 := by
  rw [Expr.type,left,right]
  rfl

theorem or_zero (take : test.eval get = some (truth flag)) (typed : x.type get = some .u64)
    (read : flag → WordVal get x a) :
    WordVal get (.cond test x (.literal .int 0)) (if flag then a else 0) := by
  have ty : (Expr.literal .int 0).type get = some .int := rfl
  have common : CType.u64.common .int = .u64 := rfl
  unfold WordVal Eval
  rw [Expr.eval,take,typed,ty]
  cases flag with
  | false => rfl
  | true =>
    have got := read rfl
    unfold WordVal Eval at got
    simp [got,truth,common,converted,word_cast]

private theorem exact_sub (a b : UInt64) :
    (if b.toNat < a.toNat then a-b else 0) = UInt64.ofNat (a.toNat-b.toNat) := by
  apply UInt64.toNat_inj.mp
  have hi := a.toNat_lt
  have lo := b.toNat_lt
  split <;> simp [UInt64.toNat_sub,UInt64.toNat_ofNat] <;> omega

theorem distance_value (hi : WordInput get x a) (lo : WordInput get y b) :
    WordVal get (distance x y) (UInt64.ofNat (a.toNat-b.toNat)) := by
  have take := (eval_binary .gt hi.2 lo.2).trans (Words.gt a b)
  have read := (eval_binary .sub hi.2 lo.2).trans (Words.sub a b)
  have value := or_zero take (word_sub_type hi.1 lo.1) (fun _ => read)
  simpa only [decide_eq_true_eq,exact_sub,distance] using value

theorem distance_nat (hi : WordInput get x a) (lo : WordInput get y b) :
    (distance x y).eval get = some ⟨.u64,(a.toNat-b.toNat : Nat)⟩ := by
  have bound : a.toNat-b.toNat < 2^64 := by have := a.toNat_lt; omega
  simpa [WordVal,Eval,UInt64.toNat_ofNat,Nat.mod_eq_of_lt bound] using distance_value hi lo

theorem increasing {t : Vive.Core.Loops.Trip} (hi : WordInput get x a) (lo : WordInput get y b)
    (post : t.postTest = false) (phase : t.phase = 0) (step_ : t.step = 1) (lt : t.relation = .less) :
    ∃ n : Nat, t.count? b.toNat a.toNat = some n ∧ (distance x y).eval get = some ⟨.u64,n⟩ :=
  ⟨_,t.unit_count post phase step_ lt b.toNat_lt a.toNat_lt,distance_nat hi lo⟩

theorem decreasing {t : Vive.Core.Loops.Trip} (hi : WordInput get x a) (lo : WordInput get y b)
    (post : t.postTest = false) (phase : t.phase = 0) (step_ : t.step = -1) (gt : t.relation = .greater) :
    ∃ n : Nat, t.count? a.toNat b.toNat = some n ∧ (distance x y).eval get = some ⟨.u64,n⟩ :=
  ⟨_,t.descending_count post phase step_ gt a.toNat_lt b.toNat_lt,distance_nat hi lo⟩

end ViveProofs.Renderer.Ordered
