-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Lifetime
import Vive.Core.Reference.BankLifetime.Birth.Plan

namespace Vive.Core.Reference.BankLifetime
open Scheduler (epoch)
namespace Birth

open System (Row)
open Table (Flow)
variable {ss us : Slots} {rs ts : Array Row} {wait next skip born : List Nat} {i : Nat} {x : Resident}

def needed (wait : List Nat) (i : Nat) (v : Option Value) :=
  i ∈ wait ∨ nonOwner v = false
instance (wait i v) : Decidable (needed wait i v) := by unfold needed; infer_instance

theorem owner_of_needed {v : Option Value} (yes : needed wait i v) (out : i ∉ wait) :
    ∃ id xs, v = some (.owner id xs) := by
  have owner := yes.resolve_left out
  cases v <;> try contradiction
  rename_i v
  cases v <;> try contradiction
  exact ⟨_,_,rfl⟩

/-- The logical cursor records whether the single introduction in this
    local slot is still pending. Observations use the physical name and
    epoch. A resident owner always has an issued logical generation. -/
def mark (r : Row) (wait : List Nat) (i : Nat) : Row :=
  {r with next := if i ∈ wait then 0 else epoch r + 1}

abbrev frame (ss : Slots) (rs : Array Row) (wait : List Nat) (skip : List Nat := []) : Table :=
  ⟨Nat,fun i => if i ∉ skip ∧ needed wait i ss[i]! then rs[i]?.map (fun r => ⟨mark r wait i,ss[i]!⟩) else none⟩

theorem get : (frame ss rs wait skip).get i = some x ↔
    i ∉ skip ∧ needed wait i ss[i]! ∧ ∃ r, rs[i]? = some r ∧ ⟨mark r wait i,ss[i]!⟩ = x := by
  dsimp only [frame]
  split <;> simp_all

theorem present (keep : i ∉ skip) (want : needed wait i ss[i]!) (at_ : rs[i]? = some r) :
    (frame ss rs wait skip).get i = some ⟨mark r wait i,ss[i]!⟩ :=
  get.mpr ⟨keep,want,_,at_,rfl⟩

def Same (s t : Table) := ∀ key realm token xs, s.Holds key realm token xs ↔ t.Holds key realm token xs

theorem Same.frame (ss : Slots) (rs : Array Row) (wait skip : List Nat) :
    Same (Birth.frame ss rs wait skip) (Table.frame ss rs skip) := by
  intro key realm token xs
  constructor
  · rintro ⟨home,range,_,⟨i,h⟩,name,age⟩
    obtain ⟨kept,_,r,at_,eq⟩ := get.mp h
    obtain ⟨rfl,slot⟩ := Resident.mk.inj eq
    exact ⟨home,range,r,⟨i,Table.frame_get.mpr ⟨kept,at_,slot⟩⟩,name,age⟩
  · rintro ⟨home,range,r,⟨i,h⟩,name,age⟩
    obtain ⟨kept,at_,slot⟩ := Table.frame_get.mp h
    have want : needed wait i ss[i]! := by rw [slot]; exact .inr rfl
    exact ⟨home,range,mark r wait i,⟨i,get.mpr ⟨kept,want,_,at_,by rw [slot]⟩⟩,name,age⟩

private theorem paired : (Table.pair s t).Holds k realm token xs ↔ s.Holds k realm token xs ∨ t.Holds k realm token xs := by
  simp only [Table.Holds,Table.pair_occurs,or_and_right,exists_or,and_or_left]

theorem Same.join (h : Same s t) (g : Same u v) : Same (Table.pair s u) (Table.pair t v) := by
  intro k realm token xs
  simp only [paired,h k realm token xs,g k realm token xs]

theorem Same.refl : Same s s := fun _ _ _ _ => Iff.rfl

end Birth

end Vive.Core.Reference.BankLifetime
