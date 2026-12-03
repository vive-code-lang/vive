-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Packed.Rearrange

/-! Each portable loop step contributes one exact field or summand.
    Relate every iteration to its mathematical prefix and prove
    defined execution of the inspected helper on all input words. -/
namespace ViveProofs.Renderer.Packed
open Vive.Core.IR
open Vive.C.Scalar
open Vive.C.Scalar.Packed (Loop loop sources reduces)
open Arithmetic.Packed (term term_lt assemble assemble_lt meaning)
variable {get : Lookup} {w : LaneWidth} {op : LaneOp} {a b i : Nat}

theorem reduces_eq (op : LaneOp) : reduces op = Arithmetic.Packed.reduces op := by cases op <;> rfl

private def piece (op : LaneOp) (w : LaneWidth) (a b i : Nat) :=
  let v := term op w.bits a b i
  if reduces op then v else v*2^(i*w.bits)

private theorem rhs (frame : Frame get (sources op) w a b i) (ok : i < size w) (ha : a < 2^64) (hb : b < 2^64) :
    U get (loop op w).rhs (piece op w a b i) := by
  have val := expression frame ok ha hb
  cases h : reduces op
  · have fit := placed ok (term_lt ((reduces_eq op).symm.trans h) w.bits a b i)
    have place := shl val (indices frame.index ok).1 (bound ok).1
    rw [Nat.mod_eq_of_lt fit] at place
    simpa [loop,piece,h,emitted,truncateExpr,Vive.C.Scalar.Packed.place] using place
  · simpa [loop,piece,h,Produces,emitted] using val

def total (op : LaneOp) (w : LaneWidth) (a b i : Nat) :=
  let f := term op w.bits a b
  if reduces op then ((List.range i).map f).sum % 2^64 else assemble w.bits f i

private theorem initial_total : total op w a b 0 = 0 := by simp [total,assemble]

theorem total_fit (hi : i ≤ size w) : total op w a b i < 2^64 := by
  have bits : i*w.bits ≤ 64 := by cases w <;> simp [size,LaneWidth.bits] at * <;> omega
  cases h : reduces op
  · simp only [total,h,Bool.false_eq_true,↓reduceIte]
    exact Nat.lt_of_lt_of_le (assemble_lt _ _ _ (term_lt ((reduces_eq op).symm.trans h) w.bits a b))
      (Nat.pow_le_pow_right (by decide) bits)
  · simp only [total,h,↓reduceIte]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem update (ok : i < size w) :
    binary (loop op w).op (num (total op w a b i)) (num (piece op w a b i)) =
      some (num (total op w a b (i+1))) := by
  cases h : reduces op
  · simp only [loop,h,Bool.false_eq_true,↓reduceIte,piece]
    have digits := term_lt ((reduces_eq op).symm.trans h) w.bits a b
    rw [or64 (total_fit (Nat.le_of_lt ok)) (placed ok (digits i))]
    have lower := assemble_lt w.bits _ i digits
    have eq := (Nat.two_pow_add_eq_or_of_lt lower (term op w.bits a b i)).symm
    simp only [total,h,Bool.false_eq_true,↓reduceIte,Arithmetic.Packed.assemble_succ]
    rw [Nat.or_comm,Nat.mul_comm (term op w.bits a b i),eq,Nat.add_comm]
  · simp only [loop,h,↓reduceIte,total,piece,add64,List.range_succ,List.map_append,List.map_cons,
      List.map_nil,Arithmetic.Packed.sum_snoc,Nat.mod_add_mod]

private theorem step (ok : i < size w) (ha : a < 2^64) (hb : b < 2^64) :
    (loop op w).step (num a) (num b) (num (total op w a b i)) i = some (num (total op w a b (i+1))) := by
  obtain ⟨vars,init,frame⟩ := prepared (s := sources op) (a := a) (b := b) (acc := total op w a b i) ok
  unfold Loop.step
  change Vive.C.Scalar.Packed.declarations (loop op w).locals _ = some vars at init
  rw [init]
  have out := rhs frame ok ha hb
  simp only [bind,pure,Option.bind]
  rw [out]
  change (binary (loop op w).op (num (total op w a b i)) (num (piece op w a b i))).bind
    (fun r => some (converted .u64 r.val)) = _
  rw [update ok]
  simp [num,converted,exact64 (total_fit (op := op) (a := a) (b := b) ok)]

theorem iterations (n : Nat) (upto : n ≤ size w) (ha : a < 2^64) (hb : b < 2^64) :
    (List.range n).foldlM ((loop op w).step (num a) (num b)) (num 0) = some (num (total op w a b n)) := by
  induction n with
  | zero => simp [initial_total]
  | succ n ih =>
    rw [List.range_succ,List.foldlM_append,ih (by omega)]
    simp [step (op := op) (w := w) (i := n) upto ha hb]

theorem entire (op : LaneOp) (w : LaneWidth) (a b : UInt64) :
    total op w a.toNat b.toNat (size w) = (op.eval w a b).toNat := by
  rw [Arithmetic.Packed.eval_eq,total,reduces_eq]
  rfl

theorem portable (op : LaneOp) (w : LaneWidth) (a b : UInt64) :
    (loop op w).apply a b = some (num (op.eval w a b).toNat) := by
  have count : (loop op w).size = size w := rfl
  have valid : size w < 2^32 := by cases w <;> decide
  simp only [Loop.apply,count,guard,valid,↓reduceIte,pure_bind]
  have h := iterations (op := op) (size w) (Nat.le_refl _) a.toNat_lt b.toNat_lt
  rw [entire] at h
  exact h

theorem inspected (read : Vive.C.Scalar.Packed.readLoop name text = some (loop op w)) (a b : UInt64) :
    ((Vive.C.Scalar.Packed.readLoop name text).bind (·.apply a b)) = some (num (op.eval w a b).toNat) := by
  rw [read]
  exact portable op w a b

end ViveProofs.Renderer.Packed
