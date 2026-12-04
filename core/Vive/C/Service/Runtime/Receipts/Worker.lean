-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Receipts.Collect
import Vive.C.Service.Body.Owners

/-!
# Executing the parsed owner destructor

Its receipt callback publishes the bank and epoch of an issued
owner, including a zero-length owner. Its free uses the owner's
live heap allocation. The descriptor clears its pointer and length.
Collection later yields the modeled public row receipts.
-/
namespace Vive.C.Service.Runtime.Receipts

open Mapped.Owners.Runtime (Action)
open Body (World Handle Buffer)

def record (k : Kernel) (s : Store Tag) (allocated : Option Nat) (entry : Tag) : Result (Store Tag) :=
  match allocated with
  | none => .error (.exit k.appendFailure)
  | some id => if (s.pool.value id).isNone then .ok (s.append ⟨id,k.tag entry⟩) else .error .undefined

def join (k : Kernel) (s : Store Tag) (allocated : Option Nat) (tag : Option Tag) : Result (Store Tag) :=
  match tag with
  | none => .ok s
  | some v => record k s allocated v

theorem failed (cert : Certificate src) : record cert.code s none tag = .error (.exit 70) := by rw [cert.shape]; rfl

def Supply (s : Store Tag) (pending : Option Tag) (allocated : Option Nat) :=
  pending.isSome → ∃ i, allocated = some i ∧ s.pool.fresh i

theorem joined (cert : Certificate src) (prior : Records s vals) (alloc : Supply s pending ptr) :
    ∃ z, join cert.code s ptr pending = .ok z ∧ Records z (vals ++ pending.toList) := by
  cases pending with
  | none => exact ⟨s,rfl,by simpa using prior⟩
  | some v =>
    obtain ⟨i,rfl,fresh⟩ := alloc rfl
    refine ⟨s.append ⟨i,v⟩,?_,prior.append fresh v⟩
    simp [join,record,cert.tag,show s.pool.value i = none from fresh]

abbrev Heap := Array (Option Buffer)

structure Owner where
  heap : Heap
  handle : Handle
  log : Store Tag

def action (k : Kernel) (ptr : Option Nat) (s : Owner) : Action → Result Owner
  | .receipt => do return {s with log := ← join k s.log ptr s.handle.stamp}
  | .free => match Body.releaseStorage s.heap s.handle.ptr with
    | none => .error .undefined
    | some heap => .ok {s with heap}
  | .clearPointer => .ok {s with handle := {s.handle with ptr := none}}
  | .clearLength => .ok {s with handle := {s.handle with count := 0}}

def Certificate.release (cert : Certificate src) (ptr : Option Nat) (owner : Owner) :=
  cert.library.release.foldlM (action cert.code ptr) owner

private theorem disposed (ran : Body.dispose w h = some (z,after)) :
    Body.releaseStorage w.heap h.ptr = some z.heap ∧ z.released.toList = w.released.toList ++ h.stamp.toList ∧
      after = {h with ptr := none,count := 0} := by
  change (Body.releaseStorage w.heap h.ptr >>= fun next =>
    some ({w with heap := next,released := h.stamp.elim w.released w.released.push},{h with ptr := none,count := 0})) = _ at ran
  obtain ⟨_,ok,done⟩ := Option.bind_eq_some.mp ran
  cases done
  refine ⟨ok,?_,rfl⟩
  cases h.stamp <;> simp

theorem Certificate.disposes (cert : Certificate src) (prior : Records log w.released.toList)
    (issued : Supply log h.stamp ptr) (call : Body.dispose w h = some (z,after)) :
    ∃ next, cert.release ptr ⟨w.heap,h,log⟩ = .ok ⟨z.heap,after,next⟩ ∧ Records next z.released.toList := by
  obtain ⟨alive,tags,cleared⟩ := disposed call
  obtain ⟨out,logged,rep⟩ := joined cert prior issued
  refine ⟨out,?_,tags.symm ▸ rep⟩
  simp [release,cert.actions,Receipts.release,List.foldlM,action,logged,alive,cleared,bind,Except.bind,pure,Except.pure]

theorem Certificate.output (cert : Certificate src) (w : World) (prior : Records journal w.released.toList)
    (count : Nat) (status : Int) :
    let worker := w.output count status
    ∃ done, drain cert.code (fun _ => true) worker.rows journal.pool worker.released.length =
      .ok (Service.collect worker.rows worker.released,done) ∧ Rep done [] :=
  cert.projected prior _

end Vive.C.Service.Runtime.Receipts
