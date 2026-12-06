-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.PackedPredicate.Stride

namespace Vive.Core.PackedPredicate

/-- Number of complete fields before the trip limit or the first short read. -/
def available (offset extent width count : Nat) := min count ((extent - offset) / width)

theorem available_fits (before : j < available offset extent width count) :
    offset + (j+1)*width ≤ extent := by
  have leq : j+1 ≤ (extent-offset)/width :=
    Nat.le_trans before (Nat.min_le_right _ _)
  have enough := Nat.le_trans (Nat.mul_le_mul_right width leq) (Nat.div_mul_le_self (extent-offset) width)
  by_cases first : offset ≤ extent
  · omega
  · rw [Nat.sub_eq_zero_of_le (by omega),Nat.zero_div] at leq
    omega

theorem available_short (w : 0 < width) (rest : available offset extent width count < count) :
    extent < offset + (available offset extent width count + 1)*width := by
  have end_ : available offset extent width count = (extent-offset)/width := by
    unfold available at *; omega
  rw [end_]
  have lt : (extent-offset) < ((extent-offset)/width+1)*width := (Nat.div_lt_iff_lt_mul w).mp (Nat.lt_succ_self ((extent-offset)/width))
  omega

inductive Stop (α) where
  | exhausted (index : Nat) (last : α)
  | found (index : Nat) (value : α)
  | short (index : Nat) (last : α)

section
variable (test : α → Bool)

/-- Each position contains the loaded value and any state computed from it.
    Absence denotes a checked read that would refuse. -/
def walk (i : Nat) (last : α) : List (Option α) → Stop α
  | [] => .exhausted i last
  | none :: _ => .short i last
  | some word :: tail => if test word then .found i word else walk (i+1) word tail

private def stops : Option α → Bool
  | none => true
  | some x => test x

def prior (last : α) : List (Option α) → α
  | [] => last
  | x :: xs => prior (x.getD last) xs

theorem skip (clear : xs.any (stops test) = false) :
    walk test i last (xs ++ tail) = walk test (i+xs.length) (prior last xs) tail := by
  induction xs generalizing i last with
  | nil => simp [prior]
  | cons cell xs ih =>
    cases cell with
    | none => simp [stops] at clear
    | some v =>
      simp only [List.any_cons,stops,Bool.or_eq_false_iff] at clear
      simp [walk,clear.1,ih clear.2,prior,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem first (stop : xs.any (stops test) = true) :
    walk test i last (xs ++ tail) = walk test i last xs := by
  induction xs generalizing i last with
  | nil => simp at stop
  | cons cell xs ih =>
    cases cell with
    | none => rfl
    | some v =>
      by_cases hit : test v
      · simp [walk,hit]
      · have rest : xs.any (stops test) = true := by simpa [stops,hit] using stop
        simp [walk,hit,ih rest]

/-- Inspect only the first block with a hit or a short read. Resuming after
    whole blocks retains the last successful state, even if the next read fails. -/
def grouped (i : Nat) (last : α) : List (List (Option α)) → Stop α
  | [] => .exhausted i last
  | block :: rest =>
    if block.any (stops test) then walk test i last block
    else grouped (i + block.length) (prior last block) rest

/-- Includes a scalar first probe, arbitrary complete batches and a final tail.
    Position, observed value and exit kind are independent of the partition. -/
theorem grouped_exact (blocks : List (List (Option α))) :
    grouped test i last blocks = walk test i last blocks.flatten := by
  induction blocks generalizing i last with
  | nil => rfl
  | cons b rest ih =>
    by_cases h : b.any (stops test)
    · simpa only [grouped,if_pos h,List.flatten_cons] using (first test h).symm
    · rw [grouped,if_neg h,List.flatten_cons,ih,skip test (Bool.eq_false_iff.mpr h)]

end

/-- On every completed prefix the trip limit retains its entry value. -/
theorem Plan.limit_kept (p : Plan) (s : Frame) (vs : List UInt64) :
    input (p.toAddress.passed s p.mask vs) p.limit = input s p.limit := by
  simpa using (p.toAddress.passed_related p.valid (s := s) (mask := p.mask) (vs := vs)).input p.stable

private theorem toNat_plus (base : UInt64) (n : Nat) (room : base.toNat + n < UInt64.size) :
    (base + n.toUInt64).toNat = base.toNat + n := by
  have eq : base + n.toUInt64 = (base.toNat + n).toUInt64 := by
    simp [UInt64.ofNat_add]
  rw [eq]
  exact UInt64.toNat_ofNat_of_lt room

/-- From the first wrapped offset through the last complete field and the
    next probe, clipping bounds both word additions by their extents. -/
theorem Address.clipped (a : Address) (ok : a.Valid) (s : Frame) (len limit : UInt64)
    (room : (a.origin s).toNat ≤ len.toNat) (start : (s a.cursor).toNat ≤ limit.toNat)
    (fits : vs.length ≤ available (a.origin s).toNat len.toNat a.bytes (limit.toNat - (s a.cursor).toNat)) :
    (a.passed s mask vs a.cursor).toNat = (s a.cursor).toNat + vs.length ∧
    (a.origin (a.passed s mask vs)).toNat = (a.origin s).toNat + vs.length * a.bytes := by
  have index := Nat.le_trans fits (Nat.min_le_left _ _)
  have last := Nat.le_trans fits (Nat.min_le_right _ _)
  have off := Nat.le_trans (Nat.mul_le_mul_right a.bytes last) (Nat.div_mul_le_self _ _)
  constructor
  · rw [a.passed_cursor ok]
    apply toNat_plus
    have := limit.toNat_lt_size
    omega
  · rw [a.passed_origin ok, UInt64.mul_comm, ← UInt64.ofNat_mul]
    apply toNat_plus
    have := len.toNat_lt_size
    omega
end Vive.Core.PackedPredicate
