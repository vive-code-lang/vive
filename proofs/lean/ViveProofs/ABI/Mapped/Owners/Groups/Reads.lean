-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Groups.Access
import ViveProofs.ABI.Mapped.Owners.Read

/-! A read from an initialized owner returns the same word in
the Reference slot and C lvalue. The index may be a literal or
a live parameter, with or without an emitted guard. -/
namespace ViveProofs.ABI.Mapped.Owners.Groups

open Vive.Core Native.MappedC
open Native.MappedC.Bodies (Context Inventory Key Row Valid inputs results emit erase hasWord)
open Native.MappedC.Owners.Groups
open Reference Reference.Machine
open Vive.C.Mapped
open Vive.C.Mapped.Body (Cells Space Point Block)
open Vive.C.Mapped.Owners (Operation Ledger Allocator)
open ABI.Mapped.Bodies (Holds Rep Stack Path)

variable {u : Inventory} {key : Key} {g : Group u key} {w : Context}
variable {space : Space} {policy : RunPolicy} {alloc : Allocator} {pc : Nat}
variable {slots : Slots} {mem : Memory} {cells : Cells} {l : Ledger}
variable {ks : List Continuation} {cs : List Body.Saved}

variable (c : Current g space policy w pc slots ks mem cells cs l)
include c

theorem load (site : w.proc.code[pc]? = some (.step (.load d src idx) y n))
    (fetch : w.worker.fetch (Vive.C.label pc) = some (.owner (.load d src idx (Vive.C.label y) fall)))
    (has : access u.graph w pc src idx n fall) (dest : gives w pc d y .word) :
    Progress g space policy alloc w pc slots ks mem cells cs l := by
  obtain ⟨owner,index,fail⟩ := has
  obtain ⟨id,words,source,val,_⟩ := retained c owner
  obtain ⟨i,read,pos⟩ := Holds.wordAt c.held index
  by_cases valid : i.toNat < words.size
  · let x := words[i.toNat]
    have avail : words.toSubarray[i.toNat]? = some x := view words _ (getElem?_pos words _ valid)
    refine replace c site dest fetch rfl ?_ ?_ (.word (n := x))
    · simp [runOp,readWords,val,pos,avail,bind,Except.bind,pure,Except.pure]
    · simp [Operation.execute,fetched source,read,Nat.not_le.mpr valid,valid,x]
  · obtain ⟨rfl,no⟩ := missed c fail (by rw [site]; rfl) val pos valid
    have missing : words.toSubarray[i.toNat]? = none := by
      rw [getElem?_neg]
      simpa [Array.toSubarray,Subarray.size] using valid
    refine decline c site no fetch ?_ ?_
    · simp [runOp,readWords,val,pos,missing,bind,Except.bind,pure,Except.pure]
    · simp [Operation.execute,fetched source,read,Nat.le_of_not_gt valid]

end ViveProofs.ABI.Mapped.Owners.Groups
