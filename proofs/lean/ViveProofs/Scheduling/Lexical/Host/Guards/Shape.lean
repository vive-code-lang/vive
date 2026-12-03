-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Guards.Intervals

namespace ViveProofs.Scheduling.Lexical.Host.Guards

open Vive.Compiler.Correspondence.Lexical (Row Shape Domain)
open Vive.Compiler.Correspondence.SignedWord (integer)

private theorem signed (x : UInt64) :
    integer x = if x.toNat < 2^63 then (x.toNat : Int) else (x.toNat : Int)-2^64 := by
  unfold integer BitVec.toInt
  change (if 2*x.toNat < 2^64 then (x.toNat : Int) else _) = _
  split <;> split <;> first | rfl | omega

private def between (slot : Nat) (lo hi : Int) :=
  (Formula.lt slot lo.toNat).neg.both (Formula.lt slot (hi+1).toNat)

private theorem bounds : (between i lo hi).holds ws ↔ lo ≤ (ws i).toNat ∧ ((ws i).toNat : Int) ≤ hi := by
  simp only [between,Formula.both_holds,Formula.neg_holds,Formula.lt_holds]
  omega

private def scalar (slot : Nat) (d : Domain) : Formula :=
  let positive := between slot d.lower d.upper
  if d.signed then
    let small := Formula.lt slot (2^63)
    let negative := between slot (d.lower+2^64) (d.upper+2^64)
    (small.both positive).either (small.neg.both negative)
  else positive

private theorem exact_scalar (d : Domain) : (scalar i d).holds ws ↔ d.contains (ws i) := by
  cases h : d.signed <;> simp [scalar,h,bounds,Domain.contains,Domain.value,Domain.number,signed]
  split <;> omega

abbrev Raw := List (Option UInt64)

def mask (xs : Raw) := xs.map Option.isSome

def word (xs : Raw) (i : Nat) := xs[i]?.join.getD 0

private def row : List Bool → Row → Nat → Formula
  | [], [], _ => .yes
  | false::mask, cells, i => row mask cells (i+1)
  | true::mask, d::ds, i => (scalar i d).both (row mask ds (i+1))
  | _, _, _ => .no

private theorem row_iff (xs : Raw) (cells : Row) {read : Words}
    (at_ : ∀ {k v}, xs[k]?.join = some v → read (i+k) = v) :
    (row (mask xs) cells i).holds read ↔ cells.holds (xs.filterMap id) := by
  induction xs generalizing cells i with
  | nil => cases cells <;> rfl
  | cons x xs ih =>
    have tail {k : Nat} {v} (lookup : xs[k]?.join = some v) : read (i+1+k) = v := by
      simpa [Nat.add_assoc,Nat.add_comm 1] using at_ (k := k+1) lookup
    cases x with
    | none => exact ih cells tail
    | some v =>
      have head : read i = v := at_ (k := 0) rfl
      cases cells with
      | nil => rfl
      | cons d ds =>
        change ((scalar i d).both (row (mask xs) ds (i+1))).holds read ↔ d.contains v ∧ Row.holds ds (xs.filterMap id)
        rw [Formula.both_holds,exact_scalar,head,ih ds tail]

def shape (expected : Shape) (slots : List Bool) := Formula.any (fun d => row slots d 0) expected.rows

theorem shape_iff (expected : Shape) (xs : Raw) :
    (shape expected (mask xs)).holds (word xs) ↔ expected.contains (xs.filterMap id) := by
  have at_ {k : Nat} {v} (h : xs[k]?.join = some v) : word xs (0+k) = v := by simp only [word,Nat.zero_add,h,Option.getD_some]
  simp [shape,Shape.contains,row_iff xs _ at_]

end ViveProofs.Scheduling.Lexical.Host.Guards
