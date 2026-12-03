-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Packed.Vector.Item

/-! Reconstruct the word written by the vector memcpy, or the
    scalar returned by a reduction. A sum over the widened lanes
    is exact for 8- and 16-bit products. The two 32-bit products
    can overflow their 64-bit accumulator and wrap as specified. -/
namespace ViveProofs.Renderer.Packed.SIMD
open Vive.Core.IR
open Vive.C.Scalar
open Vive.C.Scalar.Packed
open Vive.C.Scalar.Packed.Vector (Code code operation)
open Arithmetic.Packed (term field_lt)
variable {a b : UInt64} {w : LaneWidth} {op : LaneOp}

private theorem sum_bound (xs : List Nat) (f : Nat → Nat) (h : ∀ i, f i ≤ n) :
    (xs.map f).sum ≤ xs.length*n := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have := h x
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

private theorem sum_width (h : n ≤ size w * base w) : n % 2^(2*w.bits) = n % 2^64 := by
  cases w <;> simp [size,base,LaneWidth.bits] at * <;> omega

private theorem dot_width (h : n ≤ size w * 2^(2*w.bits)) : n % 2^(min 64 (4*w.bits)) = n % 2^64 := by
  cases w <;> simp [size,LaneWidth.bits,Nat.min_def] at * <;> omega

private theorem sum_mod (w : LaneWidth) (a b : Nat) :
    let n := ((List.range (size w)).map (term .sum w.bits a b)).sum
    n % 2^(2*w.bits) = n % 2^64 := by
  apply sum_width
  have h := sum_bound (List.range (size w)) (term .sum w.bits a b)
    (n := base w) (fun i => Nat.le_of_lt (field_lt w.bits a i))
  simpa using h

private theorem dot_mod (w : LaneWidth) (a b : Nat) :
    let n := ((List.range (size w)).map (term .dot w.bits a b)).sum
    n % 2^(min 64 (4*w.bits)) = n % 2^64 := by
  apply dot_width
  have h := sum_bound (List.range (size w)) (term .dot w.bits a b)
    (n := 2^(2*w.bits)) (fun _ => Nat.le_of_lt (full_product (field_lt ..) (field_lt ..)))
  simpa using h

private def contribution (op : LaneOp) (w : LaneWidth) (a b : Nat) : Nat → Nat :=
  let f := term op w.bits a b
  if reduces op then f else fun i => f i * 2^(i*w.bits)

private theorem present (op : LaneOp) (w : LaneWidth) : (operation op w).reduction.isSome = reduces op := by
  cases op <;> rfl

private theorem placed_value (i : Nat) (h : i < size w) :
    (code op w).contribution w a b i = some (contribution op w a.toNat b.toNat i) := by
  rw [Code.contribution,item _ _ _ _ _ h]
  simp only [bind,Option.bind,pure,code,present,contribution]
  cases reduces op <;> rfl

private theorem list {xs : List α} {f : α → Option β} {g : α → β} (hit : ∀ i ∈ xs, f i = some (g i)) :
    xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [hit _ (.head _),ih (fun i mem => hit _ (.tail _ mem))]

private theorem output (op : LaneOp) (w : LaneWidth) (a b : Nat) :
    ((List.range (size w)).map (contribution op w a b)).sum % 2^((operation op w).reduction.getD 64) =
      total op w a b (size w) := by
  cases keep : reduces op with
  | false =>
    have none_ : (operation op w).reduction = none := by
      have h := (present op w).trans keep
      cases e : (operation op w).reduction <;> simp_all
    have fit := total_fit (op := op) (a := a) (b := b) (Nat.le_refl (size w))
    simp only [contribution,total,none_,keep,Bool.false_eq_true,↓reduceIte,Option.getD_none] at *
    exact Nat.mod_eq_of_lt fit
  | true =>
    cases op <;> try contradiction
    · exact sum_mod w a b
    · exact dot_mod w a b

theorem simd (op : LaneOp) (w : LaneWidth) (a b : UInt64) :
    (code op w).apply w a b = some (num (op.eval w a b).toNat) := by
  have each : (List.range (Vector.size w)).mapM ((code op w).contribution w a b) =
      some ((List.range (size w)).map (contribution op w a.toNat b.toNat)) :=
    list (fun i hi => placed_value i (List.mem_range.mp hi))
  rw [Code.apply,each]
  simp only [code,bind,Option.bind,pure]
  rw [output,entire]
  simp only [converted,exact64 (op.eval w a b).toNat_lt]

theorem inspected (read : Vector.read name w text = some (code op w)) (a b : UInt64) :
    ((Vector.read name w text).bind (·.apply w a b)) = some (num (op.eval w a b).toNat) := by
  rw [read]
  exact simd op w a b

end ViveProofs.Renderer.Packed.SIMD
