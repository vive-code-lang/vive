-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Reuse

namespace Vive.Core.Reference.BankLifetime
open System (Row Word)
open Scheduler (Activation epoch)
open References (View)

variable {a b : Activation} {key : View} {v u : Option Value} {r t : Row}

/-- A bank follows its name. A later live owner either descends from
    the previous payload, or occupies a generation minted since then. -/
structure Since (r : Row) (v : Option Value) (t : Row) (u : Option Value) : Prop where
  name : r.bank = t.bank
  cursor : r.next ≤ t.next
  payload : ∀ id ys, u = some (.owner id ys) →
    (∃ xs, v = some (.owner id xs) ∧ epoch r = epoch t ∧ xs.size ≤ ys.size) ∨
      (r.next ≤ epoch t ∧ epoch t < t.next)

theorem Since.same (r : Row) (v : Option Value) : Since r v r v :=
  ⟨rfl,Nat.le_refl _,fun _ _ found => .inl ⟨_,found,rfl,Nat.le_refl _⟩⟩

theorem Since.trans (x : Since r v t u) (y : Since t u s w) : Since r v s w := by
  refine ⟨x.name.trans y.name,Nat.le_trans x.cursor y.cursor,?_⟩
  intro id zs got
  rcases y.payload id _ got with ⟨ys,before,age,larger⟩|fresh
  · rcases x.payload id _ before with ⟨xs,found,same_,grown⟩|new
    · exact .inl ⟨xs,found,same_.trans age,Nat.le_trans grown larger⟩
    · exact .inr ⟨age ▸ new.1,age ▸ Nat.lt_of_lt_of_le new.2 y.cursor⟩
  · exact .inr ⟨Nat.le_trans x.cursor fresh.1,fresh.2⟩

def Minted (r : Row) (v : Option Value) : Prop :=
  ∀ id xs, v = some (.owner id xs) → epoch r < r.next

theorem Since.minted (h : Since r v t u) (live : Minted r v) : Minted t u := by
  intro id ys held
  rcases h.payload id _ held with ⟨xs,previous,same_,_⟩|fresh
  · exact same_ ▸ Nat.lt_of_lt_of_le (live _ _ previous) h.cursor
  · exact fresh.2

def Named (banks : Array Row) : Prop :=
  ∀ (i j : Nat) (r t : Row), banks[i]? = some r → banks[j]? = some t → r.bank = t.bank → i = j

structure Valid (a : Activation) : Prop where
  names : Named a.banks
  issued : ∀ (i : Nat) r, a.banks[i]? = some r → Minted r a.frame.slots[i]!

/-- Relate two frame snapshots by the original identity of each bank.
    A move may put that bank in a different slot. -/
structure Evolution (ss : Slots) (rs : Array Row) (us : Slots) (ts : Array Row) : Prop where
  names : Named rs → Named ts
  follows : ∀ (j : Nat) t, ts[j]? = some t → ∃ (i : Nat) (r : Row), rs[i]? = some r ∧ Since r ss[i]! t us[j]!

abbrev Later (a b : Activation) := Evolution a.frame.slots a.banks b.frame.slots b.banks

theorem Evolution.same (ss : Slots) (rs : Array Row) : Evolution ss rs ss rs :=
  ⟨id,fun _ _ at_ => ⟨_,_,at_,.same _ _⟩⟩

theorem Evolution.trans (x : Evolution ss rs us ts) (y : Evolution us ts vs fs) : Evolution ss rs vs fs := by
  refine ⟨fun h => y.names (x.names h),?_⟩
  intro j s got
  obtain ⟨k,t,middle,after⟩ := y.follows j s got
  obtain ⟨i,r,old,before⟩ := x.follows k t middle
  exact ⟨i,r,old,before.trans after⟩

theorem Later.valid (h : Later a b) (initial : Valid a) : Valid b := by
  refine ⟨h.names initial.names,?_⟩
  intro j t got
  obtain ⟨_,_,at_,d⟩ := h.follows _ _ got
  exact d.minted (initial.issued _ _ at_)

theorem Valid.past (h : Valid a) (located : Locates key realm a i token xs) : Past key a i := by
  obtain ⟨row,found,bank,age⟩ := located.bank
  exact ⟨row,found,bank,age ▸ h.issued i row found _ _ located.backing⟩

/-- Any successful resolution of a past generation comes from the original
    bank, slot and owner, even across a sequence of moves and replacements. -/
theorem Later.origin (h : Later a b) (named : Named a.banks) (past : Past key a i)
    (live : Locates key realm b j token ys) :
    ∃ row xs, a.banks[i]? = some row ∧ key.epoch = epoch row ∧
      a.frame.slots[i]! = some (.owner token xs) ∧ xs.size ≤ ys.size := by
  obtain ⟨row,found,bank,old⟩ := past
  obtain ⟨t,after,name,age⟩ := live.bank
  obtain ⟨k,r,at_,same⟩ := h.follows j _ after
  have equal := named i k _ _ found at_ (bank.symm.trans (name.trans same.name.symm))
  subst k
  cases Option.some.inj (at_.symm.trans found)
  rcases same.payload _ _ live.backing with ⟨xs,taken,stamp,range⟩|fresh
  · exact ⟨row,xs,found,age.trans stamp.symm,taken,range⟩
  · omega

theorem Later.identity {id : Nat} (h : Later a b) (before : Valid a) (old : Locates key realm a i id xs)
    (now : Locates key realm b j token ys) : token = id ∧ xs.size ≤ ys.size := by
  obtain ⟨_,_,_,_,slot,extent⟩ := h.origin before.names (before.past old) now
  cases Option.some.inj (slot.symm.trans old.backing)
  exact ⟨rfl,extent⟩

/-- Once the bank has advanced beyond the captured generation and the
    owner has gone, later resolutions fail in every slot. -/
theorem Later.retired (h : Later a b) (named : Named a.banks) (past : Past key a i)
    (gone : a.frame.slots[i]! = none) (j : Nat) : has key realm b j = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,loc⟩ := has_iff.mp ok
  obtain ⟨_,_,_,_,slot,_⟩ := h.origin named past loc
  rw [gone] at slot
  contradiction

end Vive.Core.Reference.BankLifetime
