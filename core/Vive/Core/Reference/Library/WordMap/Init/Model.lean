-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Capacity
import Vive.Core.Reference.Library.WordMap.Vacant

/-! A reservation first chooses the minimum layout, then asks the modeled
    allocator for exactly that width. Only a grant publishes an owner. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Init

structure Request where
  reserve : UInt64
  policy : RunPolicy
  memory : Memory

inductive Status where
  | exhausted | denied | made
  deriving DecidableEq

def Status.all : List Status := [.exhausted,.denied,.made]
theorem Status.covers (s : Status) : s ∈ Status.all := by cases s <;> decide

namespace Request

def choice (r : Request) := Capacity.choose 0 r.reserve.toNat
def width (r : Request) := r.choice.getD Capacity.largest
def allocation (r : Request) := Reference.request r.policy r.memory r.width
def status (r : Request) : Status :=
  if r.choice.isSome then (if r.allocation.1 then .made else .denied) else .exhausted

def result (r : Request) := if r.status = .made then some (Table.blank r.width) else none
def final (r : Request) := if r.choice.isSome then r.allocation.2 else r.memory

theorem picked (r : Request) : r.choice.isSome = (r.status != .exhausted) := by
  unfold status
  cases r.choice.isSome <;> cases r.allocation.1 <;> decide

theorem grant (r : Request) (h : r.status ≠ .exhausted) : r.allocation.1 = (r.status == .made) := by
  unfold status at *
  cases a : r.choice.isSome <;> cases b : r.allocation.1 <;> simp_all

theorem width_layout (r : Request) : Layout r.width := by
  cases e : r.choice with
  | none => rw [width,e]; exact Capacity.layout 61 (by decide)
  | some c => rw [width,e]; exact ((Capacity.selected ..).mp e).1.1

theorem success {r : Request} (h : r.result = some t) : t = Table.blank r.width ∧
    t.Valid ∧ t.len = 0 ∧ r.reserve.toNat ≤ t.capacity ∧
    (∀ c, Layout c → r.reserve.toNat ≤ room c → t.width ≤ c) ∧
    Reference.request r.policy r.memory t.width = (true,r.final) := by
  unfold result at h
  split at h <;> try contradiction
  rename_i made
  cases h
  simp only [Table.capacity,Table.blank_width,Table.blank_len,true_and]
  have ok : r.choice.isSome = true := by rw [r.picked,made]; decide
  obtain ⟨c,h⟩ := Option.isSome_iff_exists.mp ok
  have eq : r.width = c := by rw [width,h]; rfl
  have claim := (Capacity.selected ..).mp (show Capacity.choose 0 r.reserve.toNat = some r.width by rw [eq]; exact h)
  have allowed : r.allocation.1 = true := by rw [r.grant (by simp [made]),made]; decide
  refine ⟨Table.blank_valid claim.1.1,claim.1.2.2,fun c h le => claim.2 c ⟨h,Nat.zero_le c,le⟩,?_⟩
  rw [final,ok]
  change r.allocation = (true,r.allocation.2)
  exact Prod.ext allowed rfl

theorem refusal (r : Request) : r.result = none ↔
    ((∀ c, Layout c → room c < r.reserve.toNat) ∧ r.final = r.memory) ∨
      (∃ c, r.choice = some c ∧ Reference.request r.policy r.memory c = (false,r.final)) := by
  have invalid : (∀ c, Layout c → room c < r.reserve.toNat) ↔ r.choice = none := by
    rw [choice,Capacity.unavailable]; simp [Capacity.Offers]
  rw [invalid]
  cases h : r.choice with
  | none => simp [result,status,final,h]
  | some c =>
    have e : r.width = c := by rw [width,h]; rfl
    obtain ⟨ok,m,eq⟩ : ∃ ok m, Reference.request r.policy r.memory c = (ok,m) := ⟨_,_,rfl⟩
    cases ok <;> simp [result,status,final,h,allocation,e,eq]

theorem zero (r : Request) (z : r.reserve = 0) : r.result = some (Table.blank 0) ∧ r.final = r.memory := by
  have chosen : r.choice = some 0 := by
    rw [choice,z]
    exact Capacity.sufficient (.inl rfl) (by decide)
  simp [result,status,final,allocation,chosen,width,Reference.request]

end Request
end Init

end Vive.Core.Reference.Library.WordMap
