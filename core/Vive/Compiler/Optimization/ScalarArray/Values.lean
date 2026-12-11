-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Local
import Vive.Core.Reference.FrameOccupancy.Inventory

/-! Erasing an inline array or reusing a scalar slot must preserve both
    release logs and capacity when an execution unwinds. -/

namespace Vive.Compiler.Optimization.ScalarArray
open Core Reference Ownership

def Clean (v : Value) := ∀ a : Asset, a.value v = 0

theorem Clean.release (empty : Clean v) : Reference.release v = id := by
  obtain ⟨⟨owners,handles,cap⟩,inv⟩ := Destruction.inventory_exists v
  have zero (a : Asset) : a.units ⟨owners,handles,cap⟩ = 0 := (a.account inv).symm.trans (empty a)
  cases owners with
  | cons o _ => have := zero (.owner o); simp [Asset.units] at this
  | nil =>
    cases handles with
    | cons h _ => have := zero (.handle h); simp [Asset.units] at this
    | nil =>
      have capacity : cap = 0 := zero .capacity
      subst cap
      funext m
      simp [Destruction.release_inventory inv, Destruction.Inventory.apply]

theorem Clean.replicate (clean : Clean v) : Clean (.record (List.replicate n v)) := by
  intro a
  rw [Asset.record]
  apply weight.zero
  intro x member
  exact (List.mem_replicate.mp member).2 ▸ clean a

theorem Clean.exchange (held : Clean (.record xs)) (item : Clean v) (hit : xs[i]? = some old) :
    Clean (.record (xs.set i v)) ∧ Clean old := by
  have both (a : Asset) : a.value (.record (xs.set i v)) + a.value old = 0 := by
    rw [Asset.record,weight.replace _ hit,←Asset.record,held a,item a]
  exact ⟨fun a => (Nat.add_eq_zero_iff.mp (both a)).1,fun a => (Nat.add_eq_zero_iff.mp (both a)).2⟩

def free (facts : Point) (i : Nat) := disposable facts.records facts.shape.get[i]!

theorem clean (valid : Optimization.Holds facts s) (plain : free facts i) (read : liveAt s i = .ok v) : Clean v := by
  obtain ⟨_,row⟩ := valid.typed
  intro a
  simpa only [liveAt_iff.mp read,Asset.some] using omitted a (row.slot i) plain

theorem inert (valid : Optimization.Holds facts s) (plain : free facts i) : Hidden.Inert s[i]! := by
  cases h : s[i]! with
  | none => rfl
  | some v => simp [Hidden.Inert,Hidden.forget,(clean valid plain (liveAt_iff.mpr h)).release]

theorem inside (valid : Optimization.Holds facts s) (plain : free facts i) : i < s.size := by
  obtain ⟨_,row⟩ := valid.typed
  exact within row plain

def occupied (facts : Point) (i : Nat) := facts.shape.get[i]!.present == some true

theorem read (valid : Optimization.Holds facts s) (hit : occupied facts i) : ∃ v, liveAt s i = .ok v := by
  obtain ⟨_,row⟩ := valid.typed
  exact row.live (eq_of_beq hit)

def contains (facts : Point) (i index : Nat) :=
  match facts.shape.get[i]!.kind with
  | some (.product ts) => decide (index < ts.length)
  | _ => false

theorem element (valid : Optimization.Holds facts s) (test : contains facts i index) :
    ∃ xs v, liveAt s i = .ok (.record xs) ∧ xs[index]? = some v := by
  unfold contains at test
  split at test <;> try contradiction
  rename_i types kind
  obtain ⟨_,row⟩ := valid.typed
  obtain ⟨_,at_,shape⟩ := row.operand (.inr kind)
  cases shape with
  | product length _ =>
    exact ⟨_,_,at_,getElem?_pos _ index (by simp only [decide_eq_true_eq] at test; omega)⟩

end Vive.Compiler.Optimization.ScalarArray
