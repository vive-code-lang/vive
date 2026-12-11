-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Passing
import Vive.Core.Reference.BankLifetime.Initial

namespace Vive.Core.Reference.BankLifetime
open System (Row)
open Scheduler (World privateBanks)
open Table (frame Flow)

variable {i : Nat} {w : World} {rs : Array Row} {args : Slots}

theorem extended_size : (privateBanks w rs k).1.size = rs.size+k := by simp [privateBanks]

theorem untouched (room : i < rs.size) : (privateBanks w rs k).1[i]? = rs[i]? := by
  simp [privateBanks,Array.getElem?_append,room]

theorem local_name (outside : rs.size ≤ i) (at_ : (privateBanks w rs k).1[i]? = some r) :
    r.bank = w.nextBank + (i-rs.size) := by
  have inside := (Array.getElem?_eq_some_iff.mp at_).1
  rw [extended_size] at inside
  have room : i-rs.size < k := by omega
  simp [privateBanks,Array.getElem?_append_right outside,room] at at_
  cases at_
  rfl

theorem unowned {q : CheckedProc} (local_ : args.size ≤ i) (r : Row) :
    Minted r (entrySlots q args)[i]! := by
  intro token xs held
  have bound := Ownership.inFrame held
  have live : (entrySlots q args)[i]? = some (some (.owner token xs)) := by
    rw [getElem!_pos (entrySlots q args) i bound] at held
    simp [bound,held]
  obtain ⟨_,bad⟩ := entry_local_byte q args i local_ live
  contradiction

structure Born (base prefixLen count i : Nat) (y : Resident) : Prop where
  first : prefixLen ≤ i
  last : i < prefixLen+count
  name : y.name = base+(i-prefixLen)
  minted : y.minted

theorem Born.extend {base width count : Nat} {src dst : Nat → Option Resident}
    (source : ∀ i y, dst i = some y → (∃ x, src i = some x ∧ x.since y) ∨ Born base width count i y) :
    Flow ⟨Nat,src⟩ base ⟨Nat,dst⟩ (base+count) := by
  apply Flow.extend (s := ⟨Nat,src⟩) (t := ⟨Nat,dst⟩) (n := base) (m := base+count)
    (by omega) id (fun _ _ h => h) (Born base width count)
  · intro i j x y a b eq
    change Nat at i j
    obtain ⟨_,_,_,_⟩ := a
    obtain ⟨_,_,_,_⟩ := b
    change (i:Nat) = (j:Nat)
    omega
  · intro i y a
    change Nat at i
    obtain ⟨_,_,_,ok⟩ := a
    exact ⟨by omega,by omega,ok⟩
  · exact source

/-- A new frame gathers bank identities in actual order and gives each
    local slot a fresh name from the private interval. -/
theorem enter (q : CheckedProc) (width : rs.size = args.size) :
    Flow (frame args rs) w.nextBank
      (frame (entrySlots q args) (privateBanks w rs q.decl.locals.length).1)
      (w.nextBank+q.decl.locals.length) := by
  apply Born.extend (width := rs.size) (src := (frame args rs).get)
    (dst := (frame (entrySlots q args) (privateBanks w rs q.decl.locals.length).1).get)
  · intro i y got
    change Nat at i
    obtain ⟨_,at_,slot⟩ := Table.frame_get.mp got
    by_cases room : i < rs.size
    · rw [untouched room] at at_
      have before : args[i]! = y.value := by
        simpa only [CallInventory.value_eq_join,entrySlots,Array.getElem?_append_left (width ▸ room)] using slot
      exact .inl ⟨y,Table.frame_get.mpr ⟨by simp,at_,before⟩,.same _ _⟩
    · have outside : rs.size ≤ i := by omega
      have inside := (Array.getElem?_eq_some_iff.mp at_).1
      rw [extended_size] at inside
      exact .inr ⟨outside,inside,local_name outside at_,show Minted y.row y.value from slot ▸ unowned (width ▸ outside) _⟩

theorem supplied (q : CheckedProc) (allowed : Passable rs.size ids) (separate : ∀ i ∈ ids, i ∉ hidden)
    (values : Picked caller ids args) (size : args.size = ids.length)
    (kept : ∀ i ∉ hidden ++ ids, saved[i]! = caller[i]!) :
    Flow (frame caller rs hidden) w.nextBank
      (Table.pair (frame (entrySlots q args) (privateBanks w (gatherArgs rs ids) q.decl.locals.length).1)
        (frame saved rs (hidden ++ ids))) (w.nextBank+q.decl.locals.length) :=
  (dispatch allowed separate values kept).trans ((enter q ((gatherArgs_size rs ids).trans size.symm)).left _)

end Vive.Core.Reference.BankLifetime
