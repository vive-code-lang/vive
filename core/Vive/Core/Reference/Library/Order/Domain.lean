-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Order.Key

/-! Convert nominal bounds to unsigned guard constants. The
    compiled range tests are equivalent to mathematical membership
    for both signed and unsigned representations. -/
namespace Vive.Core.Reference.Library.Order

def signed (lo : Int) := decide (lo < 0)
def offset (lo : Int) := shift (signed lo)
def valid (lo hi : Int) := lo ≤ hi ∧ 0 ≤ lo+offset lo ∧ hi+offset lo < 2^64
instance (a b : Int) : Decidable (valid a b) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
structure Domain where
  lo : Int
  hi : Int
  fits : valid lo hi

namespace Domain
def full : Domain := ⟨0,2^64-1,by decide⟩
def get? (lo hi : Int) : Option Domain := if h : valid lo hi then some ⟨lo,hi,h⟩ else none
def isSigned (d : Domain) := signed d.lo
def read (d : Domain) := decode d.isSigned
def rank (d : Domain) := key d.isSigned
def minimum (d : Domain) := (d.lo+offset d.lo).toNat
def maximum (d : Domain) := (d.hi+offset d.lo).toNat
def contains (d : Domain) (x : UInt64) := d.lo ≤ d.read x ∧ d.read x ≤ d.hi
instance (d : Domain) (x) : Decidable (d.contains x) := inferInstanceAs (Decidable (_ ∧ _))

theorem ordered (d : Domain) : d.minimum ≤ d.maximum := by
  have ⟨le,_,_⟩ := d.fits
  unfold minimum maximum; omega
theorem max_fit (d : Domain) : d.maximum < 2^64 := by
  have ⟨_,_,fit⟩ := d.fits
  unfold maximum; omega
theorem min_fit (d : Domain) : d.minimum < 2^64 := Nat.lt_of_le_of_lt d.ordered d.max_fit
theorem rank_value (d : Domain) (x) : ((d.rank x).toNat : Int) = d.read x + offset d.lo := interpret d.isSigned x
theorem lo_test (d : Domain) (x) : d.minimum.toUInt64 ≤ d.rank x ↔ d.lo ≤ d.read x := by
  have ⟨_,min,_⟩ := d.fits
  have r := d.rank_value x
  rw [UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' d.min_fit]
  unfold minimum; omega
theorem hi_test (d : Domain) (x) : d.rank x ≤ d.maximum.toUInt64 ↔ d.read x ≤ d.hi := by
  have ⟨ordered,min,_⟩ := d.fits
  have r := d.rank_value x
  rw [UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' d.max_fit]
  unfold maximum; omega
end Domain

inductive Status where | low | pass | high
  deriving DecidableEq

namespace Domain
def status (d : Domain) (x : UInt64) :=
  if d.read x < d.lo then Status.low else if d.hi < d.read x then .high else .pass
theorem passes (d : Domain) (x) : d.contains x ↔ d.status x = .pass := by
  by_cases low : d.read x < d.lo <;> by_cases high : d.hi < d.read x <;> simp [contains,status,low,high] <;> omega
theorem above (d : Domain) (x) : d.lo ≤ d.read x ↔ d.status x ≠ .low := by
  by_cases low : d.read x < d.lo <;> by_cases high : d.hi < d.read x <;> simp [status,low,high] <;> omega
theorem below (d : Domain) (x) : d.read x ≤ d.hi ↔ d.status x ≠ .high := by
  have le := d.fits.1
  unfold status; split
  · simp; omega
  · split <;> simp_all

def possible (d : Domain) : Status → Prop
  | .pass => True | .low => 0 < d.minimum | .high => d.maximum+1 < 2^64
instance (d : Domain) (s) : Decidable (d.possible s) := by cases s <;> dsimp [possible] <;> infer_instance
theorem valid_status (d : Domain) (x : UInt64) : d.possible (d.status x) := by
  have r := d.rank_value x
  have n := (d.rank x).toNat_lt
  have ⟨le,min,_⟩ := d.fits
  unfold status
  split
  · change 0 < (d.lo+offset d.lo).toNat; omega
  · split
    · change (d.hi+offset d.lo).toNat+1 < 2^64; omega
    · trivial
end Domain

end Vive.Core.Reference.Library.Order
