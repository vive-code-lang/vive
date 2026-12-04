-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Vectors.Exchange
import ViveProofs.ABI.Mapped.Vectors.Within
import ViveProofs.ABI.Mapped.Vectors.Shrink
import ViveProofs.ABI.Mapped.Vectors.Reserve
import ViveProofs.ABI.Mapped.Vectors.Init
import ViveProofs.ABI.Mapped.Vectors.Capacity
import ViveProofs.ABI.Mapped.Vectors.Release
import ViveProofs.ABI.Mapped.Vectors.Transfers

/-! A checked vector operation and its parsed C statements reach
the next aligned pair of worker states. -/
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


theorem progress (c : Current g space policy w pc slots ks mem cells cs l) (rule : Rule w pc instr op)
    (site : w.proc.code[pc]? = some instr) (read : At w pc op)
    (sync : Needed policy alloc l cells (w.worker.fetch (Vive.C.label pc))) : Progresses c alloc := by
  cases rule with
  | exchange idx item dest fail => exact exchange c site read idx item dest fail
  | swap live idx j dest fail => exact swap c site read live idx j dest fail
  | within live args dest fail => exact within c site read live args dest fail
  | shrink live arg dest fail => exact shrink c site read live arg dest fail sync
  | reserve live arg dest fail => exact reserve c site read live arg dest fail sync
  | init arg dest fail => exact init c site read arg dest fail sync
  | capacity src dest => exact capacity c site read src dest
  | push ok fail => exact push c site read ok fail
  | pop ok fail => exact pop c site read ok fail
  | release ok fail => exact releaseEmpty c site read ok fail
  | drop ok => exact drop c site read ok

end ViveProofs.ABI.Mapped.Vectors
