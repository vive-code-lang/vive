-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Copying.Ordered.Offsets
import ViveProofs.Renderer.Ordered.Runtime.Shift

/-! The five size expressions in the C helper yield exact mathematical
    offsets within the still-unwritten part of a fitted traversal. -/
namespace ViveProofs.Renderer.Copying.Ordered
open Vive.C.Copying Vive.C.Copying.Ordered

open Vive.C.Scalar
open Vive.C.Views.Runtime (lookup)
open Renderer.Ordered (WordInput)
open Renderer.Ordered.Runtime (read flag)
open Renderer.Workers (WordVal word_cast)
open Formula

variable {c : Context} {e a b : Expr} {x y : Nat}

private abbrev Input (c : Context) (e : Expr) (x : Nat) := WordInput (lookup c.inputs) e x.toUInt64

private theorem minus (l : Input c a x) (r : Input c b y) (fit : y ≤ x) : Input c (sub a b) (x-y) := by
  unfold Input sub
  rw [show (x-y).toUInt64 = x.toUInt64-y.toUInt64 from UInt64.ofNat_sub fit]
  exact l.minus r

private theorem length_ : Input c (var "n") c.n := read rfl
private theorem atDone : Input c (var "done") c.done := read rfl
private theorem count_ : Input c (var "count") c.count := read rfl
private theorem active : Input c (var "i") c.done := read rfl
private theorem distance_ : Input c (var "distance") c.distance := read rfl
private theorem width_ : Input c (var "width") c.width := read rfl
private theorem rev : (var "reverse").eval (lookup c.inputs) = some (truth c.reverse) := flag rfl

private theorem val (v : Input c e x) (fit : x < 2^64) : c.get e = some x := by
  obtain ⟨_,eq⟩ := v
  unfold WordVal Eval at eq
  simp [Context.get,eq,UInt64.toNat_ofNat_of_lt' fit]

private theorem choice (cond_ : e.eval (lookup c.inputs) = some (truth bit))
    (l : Input c a x) (r : Input c b y) : Input c (.cond e a b) (if bit then x else y) := by
  have hit := Renderer.Ordered.select cond_ l r
  cases bit <;> exact hit

private theorem front (start : Input c e x) : Input c (Formula.choose e zero) (if c.reverse then x else 0) := by
  constructor
  · rw [Formula.choose,Expr.type,start.1]; rfl
  · have nil : Eval (lookup c.inputs) zero .int 0 := rfl
    have ok := Renderer.choose rev start.2 nil
    change Eval _ _ .u64 (CType.u64.convert _) at ok
    by_cases h : c.reverse
    · simpa only [h,↓reduceIte,WordVal,word_cast,Formula.choose] using ok
    · simpa [h,WordVal,Formula.choose,show CType.u64.convert 0 = 0 from rfl] using ok

theorem first (bound : c.n < 2^64) (fit : c.distance ≤ c.n) :
    c.get positions.first = some (if c.reverse then c.n-c.distance else 0) :=
  val (front (minus length_ distance_ fit)) (by split <;> omega)

theorem source (bound : c.n < 2^64) (fit : c.count ≤ c.n) :
    c.get positions.source = some (if c.reverse then c.n-c.count else 0) :=
  val (front (minus length_ count_ fit)) (by split <;> omega)

theorem target (bound : c.n < 2^64) (fit : c.done+c.count ≤ c.n) :
    c.get positions.target = some (if c.reverse then c.n-c.done-c.count else c.done) :=
  val (choice rev (minus (minus length_ atDone (by omega)) count_ (by omega)) atDone) (by split <;> omega)

theorem current (bound : c.n < 2^64) (fit : c.done+c.width ≤ c.n) :
    c.get positions.current = some (if c.reverse then c.n-c.done-c.width else c.done) :=
  val (choice rev (minus (minus length_ active (by omega)) width_ (by omega)) active) (by split <;> omega)

theorem size (bound : c.n < 2^64) (fit : c.done ≤ c.n) :
    c.get positions.size = some (min c.done (c.n-c.done)) := by
  have l : Input c _ c.done := atDone
  have r := minus length_ atDone fit
  have cmp : (Expr.binary .lt (var "done") rest).eval (lookup c.inputs) =
      some (truth (decide (c.done < c.n-c.done))) := by
    have test := Renderer.Words.cmp .lt l.2 r.2
    change (Expr.binary .lt (var "done") rest).eval (lookup c.inputs) =
      some (truth (decide (c.done.toUInt64 < (c.n-c.done).toUInt64))) at test
    simpa only [UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' (show c.done < 2^64 by omega),
      UInt64.toNat_ofNat_of_lt' (show c.n-c.done < 2^64 by omega)] using test
  apply val _ (by omega)
  have eq := choice cmp l r
  change Input c positions.size _ at eq
  have same : (if decide (c.done < c.n-c.done) then c.done else c.n-c.done) = min c.done (c.n-c.done) := by
    split <;> simp_all only [decide_eq_true_eq] <;> omega
  rwa [same] at eq

end ViveProofs.Renderer.Copying.Ordered
