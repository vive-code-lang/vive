-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Link
import Vive.Compiler.Rendered.Host.Accounts

/-! Compose the source ownership theorem with the native ledger
simulation. On a completed invocation every issued allocation
identity occurs exactly once in the native release stream. -/
namespace ViveProofs.ABI.Mapped.Owners

open Vive.Core Native.MappedC.Bodies Native.MappedC.Owners
open Reference Reference.Machine
open Vive.C.Mapped
open Vive.C.Mapped.Body (Cells Space Point Block)
open Vive.C.Mapped.Owners (Flavor Buffer Data Ledger Allocator)
open ABI.Mapped.Bodies (Holds Rep)

open Vive.C.Scalar (Store)
open Vive.Compiler.Rendered (Request)
open Vive.Compiler.Rendered.Host.Owners (Accounts Image)
open ViveProofs.HostEntry (Prepared)
variable {input : Checked} {name : String} {req : Request} {e : Export input name req issued_}
variable {heap : Heap} {space : Space} {caller : Store} {policy : RunPolicy} {alloc : Allocator}

private theorem source (im : Image e) (ac : Accounts im.host.program name)
    (done : runHostObserved input name xs fuel policy = .ok (r,bs)) : ViveProofs.HostEntry.Accounted r := by
  obtain ⟨g,lower,eq⟩ := (Prepared.checked im.made).specialized
  have ordinary := im.ordinary
  rw [←eq] at ordinary ac
  obtain ⟨forms,⟨_,typed⟩,checked⟩ := ac
  let checks : Vive.Compiler.ProofReport.EntryChecks g.declineAssembly name := {}
  have covered : ViveProofs.Execution.Covers checks := by
    unfold ViveProofs.Execution.Covers
    rw [ordinary,if_neg Bool.false_ne_true]
    exact .inl checked
  exact ViveProofs.HostEntry.receipts lower typed forms checks covered done

def Accounted (l : Ledger) := l.released.toList.Perm (List.range l.created) ∧ l.held = 0

private theorem transfer (law : ViveProofs.HostEntry.Accounted r) (h : observed r = counted book) :
    Accounted book := by
  have issued : r.ownersCreated = book.created := congrArg Counts.created h
  have released : r.ownersReleased = book.released := congrArg Counts.released h
  have kept : r.elementsHeld = book.held := congrArg Counts.held h
  simpa only [ViveProofs.HostEntry.Accounted,issued,released,kept,Accounted] using law

private theorem receipts (done : Corresponds xs style width_ dst caller res (.returned ok fields after_,book))
    (check : ∀ r bs, res = .ok (r,bs) → ViveProofs.HostEntry.Accounted r) : Accounted book := by
  cases done with
  | returned _ eq _ _ => exact transfer (check _ _ rfl) eq

theorem released_once (rt : Runtime profile bits observe text) (hints : Vive.C.Scalar.Helpers)
    (sized : e.loans.Sized heap) (ok : e.loans.Admitted heap) (im : Image e) (ac : Accounts im.host.program name)
    (inputs : Host.initial im.toHead space heap xs)
    (objects : ¬e.byValue → Tuple.Writable (e.wrapper.destinations heap) caller e.image.count)
    (sync : Synchronized e policy alloc heap space fuel)
    (sent : linked e profile bits observe text hints heap space caller alloc fuel = some (.returned flag fields after_,book)) :
    Accounted book := by
  obtain ⟨out,ran,h⟩ := correspondence rt.borrowed.ranges hints sized ok im inputs objects sync
  rw [linked_eq rt,ran] at sent
  rw [Option.some.inj sent] at h
  exact receipts h (fun _ _ done => source im ac done)

end ViveProofs.ABI.Mapped.Owners
