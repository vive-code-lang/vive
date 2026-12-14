-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Growth.Least
import Vive.Core.Reference.Library.WordSet.Rehash.Account

/-! A shrink floor at or above the current capacity leaves storage untouched.
    Otherwise the least legal capacity must accommodate every resident. -/
namespace Vive.Core.Reference.Library.WordSet.Shrink
variable {K : Type} [Key K]

open Adapter

structure Request (fit : Bool) (K : Type := UInt64) [Key K] where
  t : Table K
  valid : t.Valid
  legal : Growth.legal t.cap
  minimum : UInt64
  policy : RunPolicy
  mem : Memory

namespace Request

def floor (r : Request fit K) := if fit then 0 else r.minimum
def active (r : Request fit K) := decide (r.floor.toNat < r.t.cap)
def need (r : Request fit K) := if r.active then max r.t.len r.floor.toNat else r.t.cap

theorem bounds (r : Request fit K) : r.t.len ≤ r.need ∧ r.need ≤ r.t.cap := by
  have live := Nat.le_trans r.t.length r.valid.extent
  unfold need active
  split <;> simp_all <;> omega

def plan (r : Request fit K) : Growth.Input := ⟨0,Nat.zero_le _,r.need.toUInt64,r.policy,r.mem⟩
def choice (r : Request fit K) := r.plan.width
def cap (r : Request fit K) := r.choice.value

theorem count (r : Request fit K) : r.plan.need.toNat=r.need :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt r.bounds.2 (cap_fit r.valid.fits))

theorem least (r : Request fit K) (l : Growth.legal n) (room : r.need ≤ n) (fits : n ≤ limit) :
    r.choice.ok ∧ r.cap ≤ n := by
  exact Growth.least 0 r.plan.need.toNat n (.inl rfl) l (Nat.zero_le _) fits (by rwa [r.count])

theorem suitable (r : Request fit K) : r.choice.ok ∧ r.need ≤ r.cap ∧ r.cap ≤ r.t.cap := by
  obtain ⟨ok,upper⟩ := r.least r.legal r.bounds.2 r.valid.fits
  have lower := (Growth.suits 0 r.plan.need.toNat (Nat.zero_le _)).2.2
  change (Growth.choose 0 r.plan.need.toNat).ok=true at ok
  rw [if_pos ok] at lower
  change r.plan.need.toNat ≤ r.cap at lower
  rw [r.count] at lower
  exact ⟨ok,lower,upper⟩

def job (r : Request fit K) : Rehash.Input K :=
  ⟨r.t,r.valid,r.cap,Nat.le_trans r.bounds.1 r.suitable.2.1,Nat.le_trans r.suitable.2.2 r.valid.fits,r.mem,r.policy⟩

def result (r : Request fit K) := r.job.result

theorem inactive (r : Request fit K) (h : r.active=false) : r.result=⟨true,r.t,r.mem⟩ := by
  have b := r.suitable.2
  simp only [need,h,Bool.false_eq_true,↓reduceIte] at b
  exact Rehash.keeps r.job (Nat.le_antisymm b.2 b.1)

theorem preserves (r : Request fit K) : r.result.t.Valid ∧ r.result.t.items=r.t.items :=
  Rehash.represents r.job
theorem success (r : Request fit K) (h : r.result.ok) :
    r.result.t.cap=r.cap ∧ Growth.legal r.cap ∧ r.need ≤ r.cap ∧ r.cap ≤ r.t.cap :=
  ⟨Rehash.success r.job h,Growth.allowed 0 _ (.inl rfl),r.suitable.2⟩
theorem refused (r : Request fit K) (h : r.result.ok=false) : r.result.t=r.t :=
  Rehash.refused r.job h

def args (r : Request fit K) (t : Table K) :=
  if fit then #[some t.owner] else #[some t.owner,word r.minimum]

end Request
def spec (r : Request fit K) : Call :=
  ⟨r.args r.t,r.mem,r.policy,Rehash.work r.t.slots,r.result.ok,r.args r.result.t,r.result.mem⟩

end Vive.Core.Reference.Library.WordSet.Shrink
