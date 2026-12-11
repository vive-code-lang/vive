-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Admission
import Vive.Core.Reference.Provider.Frame
import Vive.Core.Reference.Provider.Memory
import Vive.Core.Reference.FrameOccupancy.Composition.FrameProof

namespace Vive.Core.Reference.Provider
open FrameOccupancy.Composition

def stored (records : List Record) : Payload := fun ty value => Shaped records (layout records ty) value

def loan (s : Slot) := s.ty.isByteView || (s.ty matches .ref _ | .slice _)

/-- A direct ABI can keep its loans but cannot manufacture a new loan.
    This reader also rules out locals in a native declaration. -/
def direct (d : Proc) := d.locals.isEmpty && d.args.all fun s =>
  (!loan s || (s.origins.isNone && s.live && d.liveOnExit true s && d.liveOnExit false s)) &&
    !(s.exactRoot?.bind fun n => (Check.slotIndex d n).toOption).any (carries d s)

theorem loans {i : Nat} (h : direct d = true) (slot : d.args[i]? = some s) (borrow : loan s = true) :
    s.origins = none ∧ Foreign.Retained d s := by
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 s (List.mem_of_getElem? slot)
  simpa [borrow,Foreign.Retained,and_assoc] using (Bool.and_eq_true_iff.mp row).1

/-- Mutable callback contexts may change their contents. Ordinary loans
    must keep the exact input descriptor, even after a refused callback. -/
structure Incoming (records : List Record) (d : Proc) (entry current : Slots) : Prop where
  typed : Inputs records d current
  loans : ∀ (i : Nat) s, d.args[i]? = some s → loan s = true → current[i]! = entry[i]!

theorem Incoming.start (input : Inputs records d entry) : Incoming records d entry entry :=
  ⟨input,fun _ _ _ _ => rfl⟩

/-- Conditional on the host supplying only the staged outputs actually
    promised, the caller receives the full nested ownership postcondition. -/
theorem Written.ownership {current : Slots} (abi : direct d = true) (h : Incoming records d entry current)
    (host : Written (stored records) d ok staged) :
    Outputs records d entry ok (commit d current staged ok) := by
  have empty : d.locals = [] := by simpa using (Bool.and_eq_true_iff.mp abi).1
  apply Outputs.ofFormals empty (by simp [commit])
  intro i a atSlot
  rw [result]
  cases live : d.liveOnExit ok a
  · simp [commit_at atSlot,live,Fact.Holds]
  simp only [if_true]
  let returned := (commit d current staged ok)[i]!
  have typed : ∃ v, returned = some v ∧ stored records a.ty v := by
    cases incoming : a.live
    · exact host.output atSlot incoming live
    · simpa [returned,commit_at atSlot,live,incoming,stored] using h.typed.stored i a atSlot incoming
  obtain ⟨v,value,shape⟩ := typed
  have descriptor (borrow : loan a = true) : a.origins = none ∧ a.live = true ∧ returned = entry[i]! := by
    obtain ⟨root,alive,_⟩ := loans abi atSlot borrow
    exact ⟨root,alive,by simp [returned,commit_at atSlot,live,alive,h.loans i a atSlot borrow]⟩
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp abi).2 a (List.mem_of_getElem? atSlot)
  have plain := (Bool.and_eq_true_iff.mp row).2
  change (occupied records d a i _).Holds records entry returned
  cases ty : a.ty
  case ref | slice =>
    obtain ⟨root,alive,same⟩ := descriptor (by simp [loan,ty])
    simp [occupied,ty,Ty.isByteView,Slot.exactRoot?,root,alive,Fact.Holds]
    exact ⟨same,v,value,by simpa [stored,ty] using shape⟩
  case bytes | mutbytes =>
    have bytes : a.ty.isByteView = true := by simp [ty,Ty.isByteView]
    have ⟨_,alive,_⟩ := descriptor (by simp [loan,bytes])
    simpa [occupied,ty,Ty.isByteView,Fact.Holds,Resources.bytes,returned,commit_at atSlot,live,alive] using
      h.typed.views i a atSlot alive bytes
  all_goals
    cases dep : a.exactRoot?.bind (fun n => (Check.slotIndex d n).toOption) <;>
      simp only [dep,Option.any_some,Bool.not_eq_true'] at plain
    all_goals simpa [occupied,ty,Ty.isByteView,value,dep,plain] using (Fact.stored (args := entry) shape)

theorem Contract.supply (abi : direct d = true)
    (host : Contract (stored records) d args m out) :
    FrameOccupancy.Composition.Supply records d args out.ok out.slots := by
  intro entry
  obtain ⟨_,written,frame⟩ := host.frame
  rw [frame]
  exact written.ownership abi (.start entry)

end Vive.Core.Reference.Provider
