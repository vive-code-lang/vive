-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Vectors.Step
import ViveProofs.ABI.Mapped.Owners.Groups.Reads
import ViveProofs.ABI.Mapped.Owners.Groups.Stores
import ViveProofs.ABI.Mapped.Owners.Groups.Release
import ViveProofs.ABI.Mapped.Owners.Groups.Creation

/-! The ordinary instruction and nested-call rules run in their
existing mapped worker semantics. Only explicitly parsed owner
operations can change the physical ledger. -/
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

private theorem regular (ran : Body.step space u.unit w.worker pt cs ≠ .undefined) :
    step alloc space u.unit w.worker pt cs l = (Body.step space u.unit w.worker pt cs,l) := by
  unfold step Vive.C.Mapped.Owners.step
  split
  · rename_i op eq
    simp [Body.step,eq,Block.execute] at ran
  · rfl

private theorem defined (h : ABI.Mapped.Bodies.Related g space mem policy src dst) : dst ≠ .undefined := by
  cases h <;> intro bad <;> cases bad

theorem regularStep (paired : Paired l mem)
    (linked : ABI.Mapped.Bodies.Related g space mem policy next (Body.step space u.unit w.worker pt cs)) :
    Aligned g space policy mem next (step alloc space u.unit w.worker pt cs l) := by
  rw [regular (defined linked)]
  exact ⟨mem,linked,paired,rfl⟩

variable (c : Current g space policy w pc slots ks mem cells cs l)
include c

theorem progress (sync : Needed policy alloc l cells (w.worker.fetch (Vive.C.label pc))) :
    Progress g space policy alloc w pc slots ks mem cells cs l := by
  obtain ⟨i,b,site,read,normal | own⟩ := c.valid.sites pc c.active
  · obtain ⟨next,took,linked⟩ := Bodies.matched_internal c.valid site read normal c.size c.path c.held c.parents
    exact ⟨next,took,regularStep c.paired linked⟩
  · cases own with
    | vector rule => exact ViveProofs.ABI.Mapped.Vectors.progress c rule site read sync
    | new arg dest => exact allocate c site read arg dest sync
    | supply live fit dest => exact fromWords c site read live fit dest sync
    | read src dest => exact load c site read src dest
    | write src arg dest => exact store c site read src arg dest
    | move dest => exact move c site read dest
    | free dest => exact drop c site read dest

end ViveProofs.ABI.Mapped.Owners.Groups
