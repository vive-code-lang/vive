-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Tree

namespace Vive.Core.Reference.BankLifetime
open Scheduler (Activation Task epoch)
open References (View)
open System (Word Row)

variable {a : Activation} {t : Task} {key : View} {realm i token : Nat} {xs : Array Word}

namespace Table

/-- A locator can refer to a resident bank in an active frame, a
    parked caller or an ordinary returned frame. -/
def Holds (s : Table) (key : View) (realm token : Nat) (xs : Array Word) : Prop :=
  key.realm = realm ∧ key.offset.toNat < xs.size ∧
    ∃ r, s.Occurs ⟨r,some (.owner token xs)⟩ ∧ key.bank = r.bank ∧ key.epoch = epoch r

variable {f g h : Table} {before middle after : Nat}

theorem holds_iff : (frame a.frame.slots a.banks).Holds key realm token xs ↔ ∃ i, Locates key realm a i token xs := by
  constructor
  · rintro ⟨home,range,r,⟨i,seen⟩,name,age⟩
    obtain ⟨_,at_,slot⟩ := frame_get.mp seen
    exact ⟨i,slot,home,⟨r,at_,name,age⟩,range⟩
  · rintro ⟨i,slot,home,⟨r,at_,name,age⟩,range⟩
    exact ⟨home,range,r,slot ▸ frame_occurs at_,name,age⟩

theorem Flow.identity (state : f.Valid before) (path : Flow f before g after)
    (first : f.Holds key realm token xs) (last : g.Holds key realm other ys) :
    other = token ∧ xs.size ≤ ys.size := by
  obtain ⟨_,_,a,at_,name,age⟩ := first
  obtain ⟨_,_,b,held,name',age'⟩ := last
  have since := path.first state.toNamedBelow at_ held (name.symm.trans name')
  have bound : epoch a < a.next := state.issued _ at_ _ _ rfl
  rcases since.payload _ _ rfl with ⟨_,live,_,extent⟩|fresh
  · cases Option.some.inj live; exact ⟨rfl,extent⟩
  · have old : a.next ≤ epoch b := fresh.1
    omega

/-- The cursor has advanced beyond the observed generation. A bank
    supplied at boot has cursor zero until its first allocation. -/
def Stamped (s : Table) (key : View) :=
  ∃ c, s.Occurs c ∧ c.name = key.bank ∧ key.epoch < c.row.next

theorem Holds.stamped (valid : f.Valid before) (first : f.Holds key realm token xs) : f.Stamped key := by
  obtain ⟨_,_,r,at_,bank,age⟩ := first
  exact ⟨_,at_,bank.symm,age ▸ valid.issued _ at_ _ _ rfl⟩

theorem Stamped.older (saw : f.Stamped key) (names : f.Unique) (slot : f.Occurs x) (bank : key.bank = x.name) :
    key.epoch < x.row.next := by
  obtain ⟨c,old,name,age⟩ := saw
  cases names.same old slot (name.trans bank)
  exact age

theorem Flow.continuous (state : f.NamedBelow before) (pre : Flow f before g middle) (post : Flow g middle h after)
    (first : f.Holds key realm token xs) (last : h.Holds key realm other zs)
    (origin : f.Stamped key ∨ ¬h.Stamped key) :
    ∃ ys, g.Holds key realm token ys ∧ other = token ∧ xs.size ≤ ys.size ∧ ys.size ≤ zs.size := by
  obtain ⟨home,range,a,at_,name,age⟩ := first
  obtain ⟨_,_,c,held,name',age'⟩ := last
  rcases post.follows _ held with ⟨⟨b,v⟩,mid,tail⟩|fresh
  · have dest : b.bank = c.bank := tail.name
    have head := pre.first state at_ mid ((name.symm.trans name').trans dest.symm)
    have limit : epoch a < a.next ∨ c.next ≤ epoch c := by
      rcases origin with issued | raw
      · exact .inl (age ▸ issued.older state.unique at_ name)
      · exact .inr (Nat.le_of_not_gt fun high => raw ⟨_,held,name'.symm,age' ▸ high⟩)
    have end_ : b.next ≤ c.next := tail.cursor
    have cursor : a.next ≤ b.next := head.cursor
    rcases tail.payload _ _ rfl with ⟨ys,slot,stamp,extent⟩|new
    · have same : epoch b = epoch c := stamp
      rcases head.payload _ _ slot with ⟨_,before_,_,size⟩|new
      · cases Option.some.inj before_
        change v = _ at slot
        subst v
        exact ⟨ys,⟨home,Nat.lt_of_lt_of_le range size,b,mid,name'.trans dest.symm,age'.trans same.symm⟩,rfl,size,extent⟩
      · have recent : a.next ≤ epoch b := new.1
        have born : epoch b < b.next := new.2
        omega
    · have recent : b.next ≤ epoch c := new.1
      have born : epoch c < c.next := new.2
      omega
  · have old : a.bank < before := state.bound _ at_
    have new : middle ≤ c.bank := fresh.lower
    have more := pre.more
    omega

/-- Any two successful observations of a locator bracket a continuous
    lifetime. At every intermediate step it names a resident owner
    somewhere in the task tree with the same token and enough extent. -/
theorem Flow.through (state : f.Valid before) (pre : Flow f before g middle) (post : Flow g middle h after)
    (first : f.Holds key realm token xs) (last : h.Holds key realm other zs) :
    ∃ ys, g.Holds key realm token ys ∧ other = token ∧ xs.size ≤ ys.size ∧ ys.size ≤ zs.size :=
  Flow.continuous state.toNamedBelow pre post first last (.inl (first.stamped state))

theorem Flow.retired {r : Row} (state : f.NamedBelow before) (path : Flow f before g after)
    (vacant : f.Occurs ⟨r,none⟩) (same : key.bank = r.bank) (old : key.epoch < r.next) :
    ¬g.Holds key realm token xs := by
  rintro ⟨_,_,row,live,name,age⟩
  have step := path.first state vacant live (same.symm.trans name)
  rcases step.payload _ _ rfl with ⟨_,found,_⟩|fresh
  · contradiction
  · have new : r.next ≤ epoch row := fresh.1
    omega

end Table

theorem Locates.holds (loc : Locates key realm a i token xs) (seen : Interleaving.Hosted.focus path t = some a) :
    (positions t).Holds key realm token xs := by
  obtain ⟨r,at_,name,age⟩ := loc.bank
  exact ⟨loc.realm,loc.within,r,loc.backing ▸ occurs seen at_,name,age⟩

theorem Locates.past (loc : Locates key realm a i token xs) (seen : Interleaving.Hosted.focus path t = some a)
    (valid : (positions t).Valid limit) : Past key a i := by
  obtain ⟨r,at_,name,age⟩ := loc.bank
  exact ⟨r,at_,name,age ▸ valid.issued _ (occurs seen at_) _ _ loc.backing⟩

theorem refused (gone : ∀ token xs, ¬(positions t).Holds key realm token xs)
    (seen : Interleaving.Hosted.focus path t = some a) : has key realm a i = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨_,_,loc⟩ := has_iff.mp yes
  exact gone _ _ (loc.holds seen)

end Vive.Core.Reference.BankLifetime
