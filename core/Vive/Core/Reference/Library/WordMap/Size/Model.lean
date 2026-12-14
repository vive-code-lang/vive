-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Capacity
import Vive.Core.Reference.Library.WordMap.Rehash.Outcome
import Vive.Core.Reference.Library.Adapter.Proof

/-! Reservation uses the current backing as a lower bound. Shrinking
    toward a smaller usable capacity chooses a new minimum layout
    that still holds every resident. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Size

inductive Operation where
  | reserve | shrink | fit
  deriving DecidableEq, Repr

def Operation.name : Operation → String | .reserve => "reserve" | .shrink => "shrink_to" | .fit => "shrink_to_fit"
def Operation.all : List Operation := [.reserve,.shrink,.fit]

structure Request (q : Operation) (K : Type := UInt64) [KeyForm K] [DecidableEq K] where
  table : Table K
  valid : table.Valid
  read : Pair K → Value
  argument : UInt64
  policy : RunPolicy
  mem : Memory

namespace Request

variable {K : Type} [KeyForm K] [DecidableEq K] {q : Operation}

def count (r : Request q K) := if q = .fit then 0 else r.argument.toNat
def base (r : Request q K) := if q = .reserve then r.table.width else 0

def need (r : Request q K) :=
  if q = .reserve then r.table.len+r.count else max r.table.len r.count

/-- Reservation refuses overflow immediately. If the shrink floor is
    at or above usable capacity, it leaves the storage in place. -/
def active (r : Request q K) :=
  if q = .reserve then decide (r.need < 2^64) else decide (r.count < r.table.capacity)

def chosen (r : Request q K) := Capacity.choose r.base r.need
def planned (r : Request q K) := if r.active then r.chosen else if q = .reserve then none else some r.table.width
def outcome (r : Request q K) := Rehash.attempt r.table r.planned r.policy r.mem

def args (r : Request q K) : Slots := if q = .fit then #[some (r.table.owner r.read),none,none]
  else #[some (r.table.owner r.read),word r.argument,none,none]
def output (r : Request q K) : Slots :=
  let t := some (r.outcome.table.owner r.read)
  let tag := word (if r.outcome.ok then 0 else 1)
  if q = .fit then #[t,tag,word 0] else #[t,word r.argument,tag,word 0]

theorem len_fit (r : Request q K) : r.table.len < 2^64 := Nat.lt_of_le_of_lt r.table.len_le r.valid.layout.fits

theorem capacity_fit (r : Request q K) : r.table.capacity < 2^64 := by
  have := r.valid.layout.fits
  unfold Table.capacity room
  omega

theorem count_fit (r : Request q K) : r.count < 2^64 := by
  unfold count
  split
  · decide
  · exact r.argument.toNat_lt

theorem needed (r : Request q K) : r.table.len ≤ r.need := by unfold need; split <;> omega

theorem need_fit (r : Request q K) (h : r.active) : r.need < 2^64 := by
  by_cases res : q = .reserve
  · simpa [active,res] using h
  · have := r.count_fit; have := r.len_fit
    simp [need,res]; omega

theorem base_layout (r : Request q K) : Layout r.base := by
  unfold base; split
  · exact r.valid.layout
  · exact .inl rfl

theorem legal (r : Request q K) : Rehash.Legal r.table r.planned := by
  intro n opt
  unfold planned at opt
  split at opt
  · obtain ⟨⟨lay,_,fits⟩,_⟩ := (Capacity.selected ..).mp opt
    exact ⟨lay,Nat.le_trans r.needed fits⟩
  · split at opt
    · contradiction
    · cases opt; exact ⟨r.valid.layout,r.valid.load⟩

theorem active_target (r : Request q K) (run_ : r.active) (pick : r.chosen = some n) :
    r.outcome = Rehash.resize r.table n r.policy r.mem := by simp [outcome,planned,run_,pick,Rehash.attempt]

theorem disabled (r : Request q K) (inactive : r.active = false) :
    r.outcome = ⟨q != .reserve,r.table,r.mem⟩ := by
  unfold outcome planned
  simp only [inactive,Bool.false_eq_true,↓reduceIte]
  cases q <;> simp [Rehash.attempt,Rehash.kept]

theorem unavailable (r : Request q K) (run_ : r.active) (empty : r.chosen = none) :
    r.outcome = ⟨false,r.table,r.mem⟩ := by simp [outcome,planned,run_,empty,Rehash.attempt]

structure Guarantee (r : Request q K) : Prop where
  valid : r.outcome.table.Valid
  count : r.outcome.table.len = r.table.len
  contents : ∀ k, r.outcome.table.get k = r.table.get k
  refusal : r.outcome.ok = false ↔ Rehash.refusal r.table r.planned r.policy r.mem
  retained : r.outcome.ok = false → r.outcome.table = r.table
  provided : r.active → r.outcome.ok → r.need ≤ r.outcome.table.capacity ∧ r.base ≤ r.outcome.table.width ∧
    ∀ n, Capacity.Offers r.base r.need n → r.outcome.table.width ≤ n

theorem guarantee (r : Request q K) : Guarantee r := by
  obtain ⟨v,l,c⟩ := Rehash.equivalent (policy := r.policy) (m := r.mem) r.valid r.legal
  refine ⟨v,l,c,Rehash.refuses ..,Rehash.unchanged,?_⟩
  intro a ok
  obtain ⟨n,h,proof⟩ := Rehash.accepted r.valid r.legal ok
  rw [planned,if_pos a] at h
  obtain ⟨⟨_,low,high⟩,min_⟩ := (Capacity.selected ..).mp h
  have proof_layout : r.outcome.table.width = n := proof.layout
  rw [Table.capacity,proof_layout]
  exact ⟨high,low,min_⟩

theorem overflow (r : Request .reserve K) (overflow : 2^64 ≤ r.table.len + r.argument.toNat) :
    r.outcome = ⟨false,r.table,r.mem⟩ :=
  disabled r (by simp [active,need,count]; omega)

theorem no_growth (r : Request .reserve K) (fits : r.table.len + r.argument.toNat ≤ r.table.capacity) :
    r.outcome = ⟨true,r.table,r.mem⟩ := by
  have cap := r.capacity_fit
  have a : r.active := by simp [active,need,count]; omega
  have picked : r.chosen = some r.table.width := Capacity.sufficient r.valid.layout fits
  rw [r.active_target a picked,Rehash.kept]

theorem shrink_le (r : Request q K) (shrink : q ≠ .reserve) : r.outcome.table.width ≤ r.table.width := by
  cases a : r.active
  · rw [r.disabled a]; exact Nat.le_refl _
  cases b : r.outcome.ok
  · rw [r.guarantee.retained b]; exact Nat.le_refl _
  · have low : r.count < r.table.capacity := by simpa [active,shrink] using a
    apply (r.guarantee.provided a b).2.2 r.table.width
    have fits : r.need ≤ r.table.capacity := by
      have := r.valid.load
      rw [need,if_neg shrink]; omega
    exact ⟨r.valid.layout,by simp [base,shrink],fits⟩

theorem shrink_unchanged (r : Request .shrink K) (le : r.table.capacity ≤ r.argument.toNat) :
    r.outcome = ⟨true,r.table,r.mem⟩ :=
  disabled r (by simp [active,count]; omega)

theorem fit_empty (r : Request .fit K) (empty : r.table.len = 0) :
    r.outcome = ⟨true,Table.blank 0 K,r.table.disposed r.mem⟩ := by
  by_cases zero : r.table.width = 0
  · have blank : r.table = Table.blank 0 K := by simpa [zero] using Table.blank_of_zero r.table empty
    rw [r.disabled (by simp [active,count,Table.capacity,room,zero]),blank]
    simp [Table.disposed]
  have activated : r.active := by simp [active,count,Table.capacity,room]; omega
  have choice : r.chosen = some 0 := by
    simpa [chosen,base,need,count,empty] using Capacity.sufficient (base := 0) (need := 0) (.inl rfl) (by decide)
  rw [r.active_target activated choice,Rehash.resized (Ne.symm zero) (show Reference.request r.policy r.mem 0 = (true,r.mem) by rfl)]
  rw [Table.rebuild,Table.transfer_done empty]

end Request

end Size

end Vive.Core.Reference.Library.WordMap
