-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Integer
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
  narrow : Option IntDomain := none

namespace Domain
def full : Domain := ⟨0,2^64-1,by decide,none⟩
def get? (lo hi : Int) : Option Domain := if h : valid lo hi then some ⟨lo,hi,h,none⟩ else none
def isSigned (d : Domain) := signed d.lo
def read (d : Domain) := decode d.isSigned
def rank (d : Domain) := key d.isSigned
def minimum (d : Domain) := (d.lo+offset d.lo).toNat
def maximum (d : Domain) := (d.hi+offset d.lo).toNat
def contains (d : Domain) (x : UInt64) := d.lo ≤ d.read x ∧ d.read x ≤ d.hi
instance (d : Domain) (x) : Decidable (d.contains x) := inferInstanceAs (Decidable (_ ∧ _))

theorem rank_value (d : Domain) (x) : ((d.rank x).toNat : Int) = d.read x + offset d.lo := interpret d.isSigned x
end Domain

inductive Status where | low | pass | high
  deriving DecidableEq

namespace Domain
def status (d : Domain) (x : UInt64) :=
  if d.read x < d.lo then Status.low else if d.hi < d.read x then .high else .pass
theorem passes (d : Domain) (x) : d.contains x ↔ d.status x = .pass := by
  by_cases low : d.read x < d.lo <;> by_cases high : d.hi < d.read x <;> simp [contains,status,low,high] <;> omega
theorem bounds (d : Domain) (x) :
    (d.minimum.toUInt64 ≤ d.rank x ↔ d.status x ≠ .low) ∧
    (d.rank x ≤ d.maximum.toUInt64 ↔ d.status x ≠ .high) := by
  have ⟨ordered,lo,hi⟩ := d.fits
  have r := d.rank_value x
  simp only [UInt64.le_iff_toNat_le,minimum,maximum,status]
  change ((d.lo+offset d.lo).toNat % 2^64 ≤ (d.rank x).toNat ↔ _) ∧
    ((d.rank x).toNat ≤ (d.hi+offset d.lo).toNat % 2^64 ↔ _)
  (repeat' split) <;> simp <;> omega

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
