-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Origin
import Vive.Core.Reference.Interleaving.Running
import Vive.Core.Reference.FrameOccupancy.Inventory

namespace Vive.Core.Reference.BankLifetime
open Scheduler (Activation World)
open System (Row Word)
open References (View)
open Interleaving (hit)

variable {realm : Nat} {key : View} {a b : Activation} {xs : Array Word}

def continued (a : Activation) (pc : Nat) (slots : Slots) (banks : Array Row := a.banks) : Activation :=
  {a with frame := {a.frame with pc, slots}, banks}

theorem Locates.updated (back : Locates key realm a i token xs) (size : xs.size ≤ ys.size)
    (same : b.banks[j]? = a.banks[i]?) (slot : b.frame.slots[j]! = some (.owner token ys)) :
    Locates key realm b j token ys :=
  ⟨slot,back.realm,by rw [same]; exact back.bank,Nat.lt_of_lt_of_le back.within size⟩

theorem Locates.bound (back : Locates key realm a i token xs) : i < a.frame.slots.size :=
  Ownership.inFrame back.backing

private theorem words_at {words : Array UInt64} {i : Nat} (room : i < words.size) :
    words.toSubarray[i]? = some words[i] := by
  have bound : i < words.toSubarray.size := by simpa [Array.toSubarray,Subarray.size] using room
  rw [getElem?_pos words.toSubarray _ bound]
  change some (words.toSubarray.get ⟨_,bound⟩) = _
  simp [Subarray.get,Array.toSubarray]

/-- Given a locator for a current bank owner, the ordinary Core load
    at its offset reads the actual word in the allocation. -/
theorem Locates.load (back : Locates key realm a i token xs)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.load dst i atWord) yes no))
    (index : readArg a.frame.slots atWord = .ok key.offset) :
    Scheduler.active p cfg policy a w = .ok
      (.active (continued a yes (a.frame.slots.set! dst (some (.word (xs[key.offset.toNat]'back.within))))),w) := by
  have raw : runOp policy a.frame.slots w.memory (.load dst i atWord) =
      .ok ⟨true,a.frame.slots.set! dst (some (.word (xs[key.offset.toNat]'back.within))),w.memory⟩ := by
    simp [runOp,readWords,back.read,index,words_at back.within,pure,Except.pure,bind,Except.bind]
  simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,raw,continued,bind,Except.bind,pure,Except.pure]

/-- An in-bounds write changes one cell. Every locator for this allocation
    remains valid, even when the writer chooses a different offset. -/
theorem Locates.store (back : Locates key realm a i token xs)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.store i atWord value) yes no))
    (index : readArg a.frame.slots atWord = .ok pos) (word : readArg a.frame.slots value = .ok v)
    (bound : pos.toNat < xs.size) :
    ∃ b, Scheduler.active p cfg policy a w = .ok (.active b,w) ∧ b.frame.pc = yes ∧
      Locates key realm b i token (xs.set! pos.toNat v) := by
  let ys := xs.set! pos.toNat v
  let slots := a.frame.slots.set! i (some (.owner token ys))
  have raw : runOp policy a.frame.slots w.memory (.store i atWord value) = .ok ⟨true,slots,w.memory⟩ := by
    simp [runOp,back.read,index,word,Nat.not_le_of_lt bound,ys,slots,pure,Except.pure,bind,Except.bind]
  refine ⟨continued a yes slots,?_,rfl,?_⟩
  · simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,raw,continued,bind,Except.bind,pure,Except.pure]
  · apply back.updated (b := continued a yes slots) (ys := xs.set! pos.toNat v) (by simp [Array.set!_eq_setIfInBounds]) rfl
    simp [continued,slots,ys,CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,back.bound]

theorem has_none (key : View) (empty : a.frame.slots[i]! = none) : has key realm a i = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,loc⟩ := has_iff.mp ok
  have held := loc.backing
  simp [empty] at held

/-- Core moves the bank with its payload. The original source slot
    loses its backing even if it keeps a copy of the locator. -/
theorem Locates.move (back : Locates key realm a i token xs)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.move i j) yes no))
    (dest : j < a.frame.slots.size) (bankRoom : j < a.banks.size) (apart : i ≠ j) :
    ∃ b, Scheduler.active p cfg policy a w = .ok (.active b,w) ∧ b.frame.pc = yes ∧
      Locates key realm b j token xs ∧ has key realm b i = false := by
  let slots := (a.frame.slots.set! i none).set! j (some (.owner token xs))
  let banks := (a.banks.set! i (a.banks[j]?.getD (Row.empty 0))).set! j (a.banks[i]?.getD (Row.empty 0))
  have raw : runOp policy a.frame.slots w.memory (.move i j) = .ok ⟨true,slots,w.memory⟩ := by
    simp [runOp,back.read,slots,pure,Except.pure,bind,Except.bind]
  refine ⟨continued a yes slots banks,?_,rfl,?_,?_⟩
  · simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,raw,continued,bind,Except.bind,pure,Except.pure,
      banks,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
    rfl
  · obtain ⟨row,held,_⟩ := back.bank
    apply back.updated (Nat.le_refl _)
    · simp [continued,banks,Array.set!_eq_setIfInBounds,bankRoom,held]
    · simp [continued,slots,CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,dest]
  · apply has_none
    simp [continued,slots,CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds_ne (Ne.symm apart),back.bound]

end Vive.Core.Reference.BankLifetime
