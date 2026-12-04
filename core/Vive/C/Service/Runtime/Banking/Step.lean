-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Banking.Cursor

/-!
# Linearization at the private-bank counter update

The paired function has a shared static mutex. Its stages read
the count, update the atomic counter, write the base, clear the
count, save the return value and unlock. Direct reservations may
run between any two stages.
-/
namespace Vive.C.Service.Runtime.Banking

inductive Step (code : Claim) : Nat → Machine → Option Event → Machine → Prop
  | reserve (lane n : Nat) (t : Machine) :
      Step code lane t (some (.reserve lane n t.physical.next)) (t.reserve n)
  | lock (s : Store) (key : Nat) : Step code lane (.free s) none (.held s lane key .test)
  | empty (s : Store) (k : Nat) (test : code.test.get (s.pairs k) = 0) :
      Step code lane (.held s lane k .test) none (.held s lane k .empty)
  | request (s : Store) (k : Nat) (test : code.test.get (s.pairs k) ≠ 0) :
      Step code lane (.held s lane k .test) none (.held s lane k (.count (code.count.get (s.pairs k))))
  | known (s : Store) (k : Nat) :
      Step code lane (.held s lane k .empty) (some (.claim lane k 0 (code.reply.get (s.pairs k)).toUInt64))
        (.held s lane k (.cached (code.reply.get (s.pairs k)).toUInt64))
  | fetch (s : Store) (k n : Nat) :
      Step code lane (.held s lane k (.count n)) (some (.claim lane k n s.next))
        (.held (s.bump n) lane k (.fetched s.next))
  | store (s : Store) (k : Nat) (v : UInt64) :
      Step code lane (.held s lane k (.fetched v)) none
        (.held (s.put k (code.destination.set (s.pairs k) v.toNat)) lane k (.stored v))
  | clear (s : Store) (k : Nat) (v : UInt64) :
      Step code lane (.held s lane k (.stored v)) none
        (.held (s.put k (code.clear.set (s.pairs k) code.cleared)) lane k (.cleared v))
  | cache (s : Store) (k : Nat) (v : UInt64) :
      Step code lane (.held s lane k (.cleared v)) none
        (.held s lane k (.cached (code.reply.get (s.pairs k)).toUInt64))
  | leave (s : Store) (k : Nat) (v : UInt64) :
      Step code lane (.held s lane k (.cached v)) (some (.reply lane k v)) (.free s)
  | contend (other : who ≠ lane) : Step code who (.held s lane k cur) none (.held s lane k cur)

def Action (code : Claim) (s : Store) (emitted : Option Event) (z : Store) :=
  match emitted with
  | none => s = z
  | some e => Issued code s e z

theorem Step.standard (step : Step .standard lane t e z) (ok : t.valid) :
    z.valid ∧ Action .standard t.view e z.view := by
  cases step with
  | reserve => exact ⟨Machine.preserves ok _,Machine.counter _,Machine.reservation _ _⟩
  | lock => exact ⟨trivial,rfl⟩
  | empty s k test => exact ⟨test,rfl⟩
  | request s k test => exact ⟨⟨rfl,test⟩,rfl⟩
  | known s k =>
    have prior : (s.pairs k).pending = 0 := ok
    have word : (Claim.standard.reply.get (s.pairs k)).toUInt64 = (s.pairs k).first := by simp [Claim.standard,Member.get]
    rw [word]
    exact ⟨cleared prior,prior.symm,passive prior⟩
  | fetch s k n =>
    have facts : (s.pairs k).pending = n ∧ n ≠ 0 := ok
    obtain ⟨rfl,h⟩ := facts
    exact ⟨trivial,rfl,active h⟩
  | store s k v =>
    simp [Machine.valid,Phase.valid,Action,Machine.view,Phase.view,Claim.standard,Member.set]
  | clear s k v =>
    have write : (s.pairs k).first = v := ok
    simp [Machine.valid,Phase.valid,Action,Machine.view,Phase.view,Claim.standard,Member.set,write]
  | cache s k v =>
    have done : s.pairs k = ⟨0,v⟩ := ok
    simp [Machine.valid,Phase.valid,Action,Machine.view,Phase.view,Claim.standard,Member.get,done]
  | leave => exact ⟨trivial,ok,rfl⟩
  | contend => exact ⟨ok,rfl⟩

theorem Step.refines (cert : Certificate text mode) (step : Step cert.kernel.claim lane t e z) (ok : t.valid) :
    z.valid ∧ Action cert.kernel.claim t.view e z.view := by
  rw [cert.shape] at step ⊢
  exact step.standard ok

end Vive.C.Service.Runtime.Banking
