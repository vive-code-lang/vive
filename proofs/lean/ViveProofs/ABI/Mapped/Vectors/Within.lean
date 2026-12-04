-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Vectors.Intervals

/-! All preflight comparisons precede the first write to the vector.
A successful transfer has the same live length and words as Core. -/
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


open Native.MappedC.Vectors (available)
open Vive.C.Resources.Transfer (Input)

variable (c : Current g space policy w pc slots ks mem cells cs l)
include c

theorem within (site : w.proc.code[pc]? = some (.step (Native.MappedC.Vectors.within d interval) y n))
    (read : At w pc (.within d interval (Vive.C.label y) (Vive.C.label n)))
    (live : (d,.vector) ∈ w.row pc) (args : available (w.row pc) interval)
    (dest : gives w pc d y .vector) (fail : w.next n (w.row pc)) : Progresses c alloc := by
  obtain ⟨b,src⟩ := receive c live
  obtain ⟨i,input,storage,values⟩ := Intervals.operands c.held args b
  have fit : Vive.C.Mapped.Vectors.usable i := by
    rw [Vive.C.Mapped.Vectors.usable,storage]
    exact ⟨src.valid.capacity,src.valid.extent⟩
  have raw := Intervals.reference (policy := policy) (mem := mem) src values storage
  cases h : Vive.C.Resources.Transfer.plan interval.mode i 8 with
  | none =>
    rw [h] at raw
    apply refusal c read site raw _ fail
    simp [Vive.C.Mapped.Vectors.Operation.execute,src.found,input,Library.specified,fit,h]
  | some e =>
    rw [h] at raw
    have inside : d < slots.size := c.size ▸ dest.1.1
    have valid := Intervals.valid src.valid storage h
    have gives_ : Holds _ _ _ _ _ _ := Holds.overwrite c.held inside (represented valid)
    apply next (dst := y) c read site raw rfl _ dest.2 (by simp) (kept read) gives_ rfl c.paired
    simp [Vive.C.Mapped.Vectors.Operation.execute,src.found,input,Library.specified,fit,h,
      Vive.C.Mapped.Owners.Operation.destination,Vive.C.Mapped.Vectors.Operation.destination]

end ViveProofs.ABI.Mapped.Vectors
