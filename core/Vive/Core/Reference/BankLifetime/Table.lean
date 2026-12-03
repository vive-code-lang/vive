-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Evolution

namespace Vive.Core.Reference.BankLifetime
open System (Row)

structure Resident where
  row : Row
  value : Option Value

abbrev Resident.name (c : Resident) := c.row.bank
abbrev Resident.minted (c : Resident) := Minted c.row c.value
abbrev Resident.since (c d : Resident) := Since c.row c.value d.row d.value

/-- A table indexes the bank positions that currently carry authority.
    It omits the forwarded positions in suspended callers. -/
structure Table where
  Index : Type
  get : Index → Option Resident

namespace Table

abbrev pair (s t : Table) : Table := ⟨Sum s.Index t.Index,Sum.elim s.get t.get⟩
def empty : Table := ⟨Unit,fun _ => none⟩
abbrev frame (slots : Slots) (rows : Array Row) (passed : List Nat := []) : Table :=
  ⟨Nat,fun i => if i ∈ passed then none else rows[i]?.map fun r => ⟨r,slots[i]!⟩⟩

def Occurs (s : Table) (c : Resident) : Prop := ∃ p, s.get p = some c

def Unique (s : Table) : Prop :=
  ∀ p q (x y : Resident), s.get p = some x → s.get q = some y → x.name = y.name → p = q

def Apart (s t : Table) : Prop :=
  ∀ x y, s.Occurs x → t.Occurs y → x.name ≠ y.name

structure NamedBelow (s : Table) (n : Nat) : Prop where
  unique : s.Unique
  bound : ∀ x, s.Occurs x → x.name < n

structure Valid (s : Table) (n : Nat) : Prop extends s.NamedBelow n where
  issued : ∀ x, s.Occurs x → x.minted

variable {s t : Table} {ss : Slots} {rs : Array Row} {xs : List Nat} {i : Nat} {x y : Resident}

theorem Unique.same (named : s.Unique) (hx : s.Occurs x) (hy : s.Occurs y) (eq : x.name = y.name) :
    x = y := by
  obtain ⟨i,h⟩ := hx
  obtain ⟨j,k⟩ := hy
  cases named i j _ _ h k eq
  exact Option.some.inj (h.symm.trans k)

theorem frame_get : (frame ss rs xs).get i = some x ↔
    i ∉ xs ∧ rs[i]? = some x.row ∧ ss[i]! = x.value := by
  obtain ⟨row,v⟩ := x
  dsimp only [frame]
  split <;> simp_all
  exact ⟨fun ⟨_,at_,same,v⟩ => ⟨same ▸ at_,v⟩,fun ⟨at_,v⟩ => ⟨_,at_,rfl,v⟩⟩

theorem frame_occurs (at_ : rs[i]? = some r) : (frame ss rs).Occurs ⟨r,ss[i]!⟩ :=
  ⟨i,frame_get.mpr ⟨by simp,at_,rfl⟩⟩

theorem frame_unique : (frame ss rs).Unique ↔ BankLifetime.Named rs := by
  constructor
  · intro h i j r t hi hj eq
    exact h i j ⟨r,ss[i]!⟩ ⟨t,ss[j]!⟩ (frame_get.mpr ⟨by simp,hi,rfl⟩) (frame_get.mpr ⟨by simp,hj,rfl⟩) eq
  · intro h i j r t hi hj eq
    exact h i j _ _ (frame_get.mp hi).2.1 (frame_get.mp hj).2.1 eq

theorem pair_occurs : (pair s t).Occurs x ↔ s.Occurs x ∨ t.Occurs x := by
  constructor
  · rintro ⟨i,h⟩
    cases i with
    | inl j => exact .inl ⟨j,h⟩
    | inr j => exact .inr ⟨j,h⟩
  · rintro (⟨i,h⟩ | ⟨j,h⟩)
    · exact ⟨Sum.inl i,h⟩
    · exact ⟨Sum.inr j,h⟩

theorem pair_unique : (pair s t).Unique ↔ s.Unique ∧ t.Unique ∧ s.Apart t := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · exact fun i j _ _ a b e => Sum.inl.inj (h (.inl i) (.inl j) _ _ a b e)
    · exact fun i j _ _ a b e => Sum.inr.inj (h (.inr i) (.inr j) _ _ a b e)
    · rintro _ _ ⟨i,a⟩ ⟨j,b⟩ e
      cases h (.inl i) (.inr j) _ _ a b e
  · rintro ⟨left,right,apart⟩ i j c d hi hj eq
    cases i <;> cases j
    · exact congrArg Sum.inl (left _ _ _ _ hi hj eq)
    · exact (apart _ _ ⟨_,hi⟩ ⟨_,hj⟩ eq).elim
    · exact (apart _ _ ⟨_,hj⟩ ⟨_,hi⟩ eq.symm).elim
    · exact congrArg Sum.inr (right _ _ _ _ hi hj eq)

theorem NamedBelow.more (h : s.NamedBelow n) (le : n ≤ m) : s.NamedBelow m :=
  ⟨h.unique,fun _ at_ => Nat.lt_of_lt_of_le (h.bound _ at_) le⟩

theorem NamedBelow.left (h : (pair s t).NamedBelow n) : s.NamedBelow n :=
  ⟨(pair_unique.mp h.unique).1,fun _ at_ => h.bound _ (pair_occurs.mpr (.inl at_))⟩

theorem NamedBelow.right (h : (pair s t).NamedBelow n) : t.NamedBelow n :=
  ⟨(pair_unique.mp h.unique).2.1,fun _ at_ => h.bound _ (pair_occurs.mpr (.inr at_))⟩

theorem NamedBelow.join (a : s.NamedBelow n) (b : t.NamedBelow n) (apart : s.Apart t) :
    (pair s t).NamedBelow n :=
  ⟨pair_unique.mpr ⟨a.unique,b.unique,apart⟩,fun _ h => (pair_occurs.mp h).elim (a.bound _) (b.bound _)⟩

theorem Valid.left (h : (pair s t).Valid n) : s.Valid n :=
  ⟨h.toNamedBelow.left,fun _ at_ => h.issued _ (pair_occurs.mpr (.inl at_))⟩

theorem Valid.right (h : (pair s t).Valid n) : t.Valid n :=
  ⟨h.toNamedBelow.right,fun _ at_ => h.issued _ (pair_occurs.mpr (.inr at_))⟩

end Table

end Vive.Core.Reference.BankLifetime
