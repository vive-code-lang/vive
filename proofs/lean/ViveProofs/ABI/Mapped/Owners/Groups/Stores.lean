-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Groups.Access
import ViveProofs.ABI.Mapped.Owners.Read

/-! A mutable owner update preserves the allocation identity
and all other words. The same initialized array reaches the
next worker or its caller. -/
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

private theorem map_write (data : Array UInt64) (i : Nat) (v : UInt64) :
    (data.map some).set! i (some v) = (data.set! i v).map some := by
  apply Array.ext_getElem?
  intro j
  by_cases valid : i < data.size <;> by_cases eq : i = j <;>
    simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,valid,eq]

variable (c : Current g space policy w pc slots ks mem cells cs l)
include c

theorem store (site : w.proc.code[pc]? = some (.step (.store src idx a) y n))
    (fetch : w.worker.fetch (Vive.C.label pc) = some (.owner (.store src idx a (Vive.C.label y) fall)))
    (has : access u.graph w pc src idx n fall) (arg : hasWord (w.row pc) a) (dest : gives w pc src y .fullOwner) :
    Progress g space policy alloc w pc slots ks mem cells cs l := by
  obtain ⟨owner,index,fail⟩ := has
  obtain ⟨id,words,source,val,fit⟩ := retained c owner
  obtain ⟨i,read,pos⟩ := Holds.wordAt c.held index
  obtain ⟨v,rhs,logical⟩ := Holds.wordAt c.held arg
  by_cases valid : i.toNat < words.size
  · let data := words.set! i.toNat v
    refine replace c site dest fetch rfl ?_ ?_ (.fullOwner (id := id) (words := data) (by simpa [data] using fit))
    · simp [runOp,val,pos,logical,data,Nat.not_le.mpr valid,bind,Except.bind,pure,Except.pure]
    · simp [Operation.execute,fetched source,read,rhs,data,Nat.not_le.mpr valid,map_write,Vive.C.Mapped.Owners.put]
  · obtain ⟨rfl,no⟩ := missed c fail (by rw [site]; rfl) val pos valid
    refine decline c site no fetch ?_ ?_
    · simp [runOp,val,pos,logical,Nat.le_of_not_gt valid,bind,Except.bind,pure,Except.pure]
    · simp [Operation.execute,fetched source,read,Nat.le_of_not_gt valid]

end ViveProofs.ABI.Mapped.Owners.Groups
