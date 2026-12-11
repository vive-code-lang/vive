-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Issuance

namespace Vive.Core.Reference.BankLifetime
open Scheduler (Activation World epoch)
open System (Row Word)
open References (View)
open Interleaving (hit)

variable {a b : Activation} {key : View} {w z : World} {realm i token : Nat} {xs : Array Word}

/-- The allocator has advanced past this locator's generation. -/
def Past (key : View) (a : Activation) (i : Nat) :=
  ∃ r, a.banks[i]? = some r ∧ key.bank = r.bank ∧ key.epoch < r.next

theorem Issued.past (new : Issued before i token b w z) (loc : Locates key realm b i token xs) :
    Past key b i ∧ z.allocations[token]? = some (key.bank,key.epoch) := by
  obtain ⟨r,at_,bank,age⟩ := loc.bank
  cases Option.some.inj (at_.symm.trans new.row)
  simp only [epoch] at age
  refine ⟨⟨_,new.row,bank,by simp [age]⟩,?_⟩
  simpa [bank,age] using new.record

theorem Past.refuses (old : Past key a i) (issuer : Issuer i op)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (vacant : a.frame.slots[i]! = none)
    (ran : Scheduler.active p cfg policy a w = .ok (.active b,z)) :
    has key realm b i = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,loc⟩ := has_iff.mp ok
  obtain ⟨r,at_,_,before⟩ := old
  have installed := issuer.issued site at_ vacant ran loc.backing
  obtain ⟨other,after,_,age⟩ := loc.bank
  cases Option.some.inj (after.symm.trans installed.row)
  exact Nat.ne_of_lt before age

private def closed (owner : Bool) (r : Row) := if owner then r.close?.getD r else r

private theorem closed_cursor (owner : Bool) (r : Row) :
    (closed owner r).bank = r.bank ∧ (closed owner r).next = r.next := by
  unfold closed
  cases owner <;> cases v : r.val <;> simp [Row.close?,Row.kill,v]

structure Retired (key : View) (i token : Nat) (a b : Activation) (w z : World) : Prop where
  vacant : b.frame.slots[i]! = none
  cursor : Past key a i → Past key b i
  receipt : z.memory.released = w.memory.released.push token

theorem Locates.drop (loc : Locates key realm a i token xs)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.drop i) y n)) :
    ∃ b z, Scheduler.active p cfg policy a w = .ok (.active b,z) ∧ b.frame.pc = y ∧
      Retired key i token a b w z := by
  obtain ⟨row,at_,bank,_⟩ := loc.bank
  let slots := a.frame.slots.set! i none
  let owner := a.frame.proc.decl.slots[i]!.ty == Ty.owner
  let banks := if owner then a.banks.set! i (row.close?.getD row) else a.banks
  have raw : runOp policy a.frame.slots w.memory (.drop i) =
      .ok ⟨true,slots,release (.owner token xs) w.memory⟩ := by
    simp [runOp,loc.read,slots,pure,Except.pure,bind,Except.bind]
  let next := continued a y slots banks
  refine ⟨next,{w with memory := release (.owner token xs) w.memory},?_,rfl,?_,?_,?_⟩
  · simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,raw,next,continued,bind,Except.bind,
      pure,Except.pure,banks,owner,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,at_]
    split <;> rfl
  · simp [next,continued,slots,CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,loc.bound]
  · rintro ⟨r,held,_,age⟩
    cases Option.some.inj (held.symm.trans at_)
    obtain ⟨name,cursor⟩ := closed_cursor owner row
    refine ⟨closed owner row,?_,bank.trans name.symm,by rwa [cursor]⟩
    have inside := (Array.getElem?_eq_some_iff.mp at_).1
    cases isOwner : owner <;> simp [next,continued,banks,closed,isOwner,Array.set!_eq_setIfInBounds,inside,at_]
  · simp [release]

/-- A close removes the actual backing immediately. A subsequent allocation
    in that slot cannot make a previously issued locator valid again. -/
theorem Retired.reuse (dropped : Retired key i token a b w z) (old : Past key a i)
    (issuer : Issuer i op) (site : b.frame.proc.code[b.frame.pc]? = some (.step op y n))
    (ran : Scheduler.active p cfg policy b z = .ok (.active c,w')) :
    has key realm b i = false ∧ has key realm c i = false :=
  ⟨has_none key dropped.vacant,(dropped.cursor old).refuses issuer site dropped.vacant ran⟩

end Vive.Core.Reference.BankLifetime
