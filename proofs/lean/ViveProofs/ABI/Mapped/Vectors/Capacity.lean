-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Vectors.Frame

/-! The observed capacity is the descriptor’s exact reservation size. -/
namespace ViveProofs.ABI.Mapped.Vectors

open Vive.Core Reference Reference.Machine
open Native.MappedC.Bodies (Context Inventory Key Row emit erase hasWord)
open Native.MappedC.Vectors (Rule gives closes pushes takes)
open Native.MappedC.Owners.Groups (Group)
open Vive.C.Mapped.Body (Cells Space Point Block put)
open Vive.C.Mapped.Owners (Ledger Allocator)
open Vive.C.Mapped.Vectors (Dense Library provider account)
open Vive.C.Resources (Storage)
open Vive.C.Resources.Growth (plan vacant)
open ViveProofs.ABI.Mapped.Owners (Paired Needed step atLabel transport)
open ViveProofs.ABI.Mapped.Owners.Groups (Current Progress kept advance)
open Bodies (Rep Holds)

variable {u : Inventory} {key : Key} {g : Group u key} {w : Context}
variable {space : Space} {policy : RunPolicy} {alloc : Allocator} {pc : Nat}
variable {slots : Slots} {mem : Memory} {cells : Cells} {l : Ledger}
variable {ks : List Continuation} {cs : List Vive.C.Mapped.Body.Saved}

variable (c : Current g space policy w pc slots ks mem cells cs l)
include c

theorem capacity (site : w.proc.code[pc]? = some (.step (.capacity d i) y n))
    (read : At w pc (.capacity d i (Vive.C.label y))) (live : (i,.vector) ∈ w.row pc)
    (dest : gives w pc d y .word) : Progresses c alloc := by
  obtain ⟨b,got⟩ := receive c live
  let count := b.storage.capacity.toUInt64
  have raw : runOp policy slots mem (.capacity d i) = .ok ⟨true,slots.set! d (some (.word count)),mem⟩ := by
    simp [runOp,got.read,count,bind,Except.bind,pure,Except.pure]
  have inside : d < slots.size := c.size ▸ dest.1.1
  have has : Holds _ _ _ _ _ _ := Holds.overwrite c.held inside (Rep.word (n := count))
  apply next (dst := y) c read site raw rfl _ dest.2 (by simp) (kept read) has rfl c.paired
  simp [Vive.C.Mapped.Owners.Operation.destination,Vive.C.Mapped.Vectors.Operation.destination,Vive.C.Mapped.Vectors.Operation.execute,got.found,count]

end ViveProofs.ABI.Mapped.Vectors
