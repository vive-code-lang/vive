-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.ByteScan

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
end Vive.Core.PackedPredicate
