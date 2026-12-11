-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Scheduler.Execution
import Vive.Core.Reference.CallInventory
import Vive.References

namespace Vive.Core.Reference.BankLifetime
open Scheduler (Activation)
open System (Row Word)
open References (View Right)

variable {realm : Nat}

/-- Observe the same row table used by the selected Core bank instruction. -/
def row? (a : Activation) (slot : Nat) : Option Row :=
  (Scheduler.physical a.frame.slots a.banks)[slot]?

def epoch (row : Row) := match row.val with
  | .owner age _ => age
  | _ => 0

theorem physical_of_owner {i token : Nat} (bank : a.banks[i]? = some r)
    (slot : a.frame.slots[i]! = some (.owner token cells)) :
    row? a i = some {r with val := .owner (epoch r) cells} := by
  obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp bank
  unfold row? Scheduler.physical
  rw [getElem?_pos _ i (by simp [inside])]
  simp only [List.getElem_map,List.getElem_zipIdx,Array.getElem_toList,Nat.zero_add,slot]
  rfl

theorem owner_of_physical (found : row? a i = some r) (live : r.val = .owner age cells) :
    ∃ token b, a.frame.slots[i]! = some (.owner token cells) ∧ a.banks[i]? = some b ∧
      r = {b with val := .owner (epoch b) cells} ∧ age = epoch b := by
  unfold row? Scheduler.physical at found
  obtain ⟨inside,at_⟩ := List.getElem?_eq_some_iff.mp found
  have bound : i < a.banks.size := by simpa using inside
  simp only [List.getElem_map,List.getElem_zipIdx,Array.getElem_toList,Nat.zero_add] at at_
  split at at_ <;> subst r <;> try contradiction
  rename_i token values held
  cases live
  exact ⟨_,_,held,getElem?_pos _ i bound,rfl,rfl⟩

/-- The weak locator and the actual owning array agree on realm, bank,
    epoch and extent. The token is the Reference allocation identity. -/
structure Locates (view : View) (realm : Nat) (a : Activation) (slot token : Nat) (cells : Array Word) : Prop where
  backing : a.frame.slots[slot]! = some (.owner token cells)
  realm : view.realm = realm
  bank : ∃ row, a.banks[slot]? = some row ∧ view.bank = row.bank ∧ view.epoch = epoch row
  within : view.offset.toNat < cells.size

def has (view : View) (realm : Nat) (a : Activation) (slot : Nat) : Bool :=
  (row? a slot).any (view.matches realm)

theorem has_iff : has view realm a i ↔ ∃ token cells, Locates view realm a i token cells := by
  constructor
  · intro h
    cases found : row? a i
    · simp [has,found] at h
    rename_i r
    have match_ : view.matches realm r := by simpa [has,found] using h
    obtain ⟨owns,bank,cells,live,range⟩ := (References.matches_iff ..).mp match_
    obtain ⟨id,row,slot,at_,origin,stamp⟩ := owner_of_physical found live
    rw [origin] at bank
    exact ⟨id,cells,slot,owns,⟨row,at_,bank,stamp⟩,range⟩
  · rintro ⟨token,cells,slot,here,⟨row,found,bank,stamp⟩,within⟩
    have looked := physical_of_owner found slot
    unfold has
    rw [looked,Option.any_some]
    exact (References.matches_iff ..).mpr ⟨here,bank,cells,by rw [stamp],within⟩

def capture (realm : Nat) (a : Activation) (slot : Nat) (index : Word) (mode : Right) :=
  (row? a slot).bind fun row => References.capture realm row index mode

theorem capture_iff : capture realm a i index mode = some view ↔
    view.offset = index ∧ view.right = mode ∧ ∃ token cells, Locates view realm a i token cells := by
  constructor
  · intro formed
    obtain ⟨row,found,got⟩ := Option.bind_eq_some.mp formed
    cases live : row.val <;> simp [References.capture,live] at got
    obtain ⟨inside,rfl⟩ := got
    obtain ⟨id,b,slot,at_,origin,stamp⟩ := owner_of_physical found live
    exact ⟨rfl,rfl,id,_,slot,rfl,⟨b,at_,by rw [origin],stamp⟩,inside⟩
  · rintro ⟨rfl,rfl,token,cells,slot,realm_,⟨row,found,bank,stamp⟩,within⟩
    have seen := physical_of_owner found slot
    simp [capture,seen,References.capture,within,←realm_,←bank,←stamp]

theorem Locates.read (back : Locates view realm a i token cells) :
    liveAt a.frame.slots i = .ok (.owner token cells) := by
  have at_ := back.backing
  rw [CallInventory.value_eq_join] at at_
  simp only [liveAt,at_]

theorem Locates.unique (l : Locates view realm a i token xs) (r : Locates view realm a i token' ys) :
    token = token' ∧ xs = ys :=
  Value.owner.inj (Option.some.inj (l.backing.symm.trans r.backing))

theorem Locates.capture (back : Locates view realm a i token cells) :
    BankLifetime.capture realm a i view.offset view.right = some view :=
  capture_iff.mpr ⟨rfl,rfl,_,_,back⟩

end Vive.Core.Reference.BankLifetime
