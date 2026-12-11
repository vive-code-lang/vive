-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Mutations
import Vive.Core.Reference.FrameOccupancy.Allocation

namespace Vive.Core.Reference.BankLifetime
open Scheduler (Activation World)
open System (Row Word)
open References (View)
open Interleaving (hit)

variable {a b : Activation} {w z : World} {i token : Nat} {xs : Array Word}

inductive Issuer (i : Nat) : Op → Prop
  | alloc : Issuer i (.alloc i n)
  | words : Issuer i (.fromWords i words)

/-- Issuing a receipt is conditional on both admission and the post-operation slot. -/
inductive IssueStep (cfg : Vive.Runtime.Service.RunOptions) (policy : RunPolicy) (a : Activation)
    (w : World) (i : Nat) (op : Op) (y n : Nat) : Scheduler.Task × World → Prop
  | denied (blocked : Scheduler.allocationDenied cfg a i true = true) :
      IssueStep cfg policy a w i op y n (.active (continued a n a.frame.slots),w)
  | applied (out : Effect) (allowed : Scheduler.allocationDenied cfg a i true = false)
      (raw : runOp policy a.frame.slots w.memory op = .ok out) :
      IssueStep cfg policy a w i op y n
        (let receipt := Scheduler.issueOwner a.banks i w.allocations out.slots[i]!
         (.active (continued a (if out.ok then y else n) out.slots receipt.1),
          {w with memory := out.mem, allocations := receipt.2}))

theorem Issuer.step (kind : Issuer i op) (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (ran : Scheduler.active p cfg policy a w = .ok result_) : IssueStep cfg policy a w i op y n result_ := by
  have plain : ∀ name ts args windows, op ≠ .call name ts args windows := by
    cases kind <;> simp
  cases blocked : Scheduler.allocationDenied cfg a i true <;>
    cases raw : runOp policy a.frame.slots w.memory op <;> cases kind <;>
    simp only [Scheduler.active,hit site,Scheduler.advanceFrame,Scheduler.allocation?,blocked,
      Bool.false_eq_true,↓reduceIte,Machine.advance_primitive site plain,raw,bind,Except.bind,pure,Except.pure] at ran
  all_goals cases ran
  all_goals first | exact .denied blocked | exact .applied _ blocked raw

private theorem newToken {s : Slots} (raw : newOwner policy s m i n make = .ok out)
    (vacant : s[i]! = none) (issued : out.slots[i]! = some (.owner token xs)) :
    token = m.owners ∧ out.mem.owners = token + 1 := by
  unfold newOwner at raw
  cases allowed : Reference.request policy m n with
  | mk ok mem =>
    cases ok <;> simp only [allowed,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind] at raw
    · cases raw
      simp [vacant] at issued
    · obtain ⟨cells,_,made⟩ := Result.bind_ok raw
      cases made
      have room := Ownership.inFrame issued
      have bound : i < s.size := by simpa [Array.set!_eq_setIfInBounds] using room
      simp [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,bound] at issued
      exact ⟨issued.1.symm.trans (Ownership.requested allowed).1,by simp [issued.1]⟩

private theorem Issuer.created (issuer : Issuer i op) (raw : runOp policy s m op = .ok out)
    (vacant : s[i]! = none) (issued : out.slots[i]! = some (.owner token xs)) :
    token = m.owners ∧ out.mem.owners = token + 1 := by
  cases issuer
  · obtain ⟨_,_,made⟩ := Result.bind_ok raw
    exact newToken made vacant issued
  · simp only [runOp] at raw
    exact newToken raw vacant issued

/-- The concrete owner ID and the bank's previous next epoch are
    recorded together by the scheduler at allocation. -/
structure Issued (before : Row) (i token : Nat) (b : Activation) (w z : World) : Prop where
  fresh : token = w.memory.owners
  count : z.memory.owners = token + 1
  bound : before.next < 2^64 - 1
  record : z.allocations[token]? = some (before.bank,before.next)
  row : b.banks[i]? = some {before with next := before.next + 1, val := .owner before.next #[]}

theorem Issuer.issued (issuer : Issuer i op)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (bank : a.banks[i]? = some row) (vacant : a.frame.slots[i]! = none)
    (ran : Scheduler.active p cfg policy a w = .ok (.active b,z))
    (made : b.frame.slots[i]! = some (.owner token xs)) : Issued row i token b w z := by
  cases issuer.step site ran with
  | denied => simp [continued,vacant] at made
  | applied out allowed raw =>
    change out.slots[i]! = some (.owner token xs) at made
    obtain ⟨fresh,count⟩ := issuer.created raw vacant made
    have index := (Array.getElem?_eq_some_iff.mp bank).1
    have at_ : a.banks[i]! = row := by simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bank]
    simp [Scheduler.allocationDenied,Scheduler.deniesAllocation,at_] at allowed
    refine ⟨fresh,count,by omega,?_,?_⟩ <;>
      simp [continued,Scheduler.issueOwner,Scheduler.issuedRow,made,at_,index]

end Vive.Core.Reference.BankLifetime
