-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Vectors.Frame

/-! Release consumes the original pointer and returns the capacity credit.
An empty-only release first checks the live count. -/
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


open Vive.C.Mapped.Vectors (finish)
open Vive.C.Resources (freeStorage retire)
open Reference.Library.WordVector (Buffer)

def cleared (b : Dense) := Dense.mk b.storage.cleared #[]

theorem finished (h : Received cells slots i b) : finish .specified l cells i (Vive.C.label y) =
    some (⟨Vive.C.label y,put cells i (.vector (cleared b))⟩,freeStorage l b.storage.allocation) := by
  simp [finish,Library.specified,h.found,retire,cleared]

variable (c : Current g space policy w pc slots ks mem cells cs l)
include c

private theorem dispose (site : w.proc.code[pc]? = some (.step instr y n))
    (read : At w pc op) (has : Received cells slots i b)
    (raw : runOp policy slots mem instr = .ok ⟨true,slots.set! i none,(words b).disposed mem⟩)
    (actual : op.execute .specified alloc l cells = finish .specified l cells i (Vive.C.label y))
    (dst : op.destination = i) (ok : closes w pc i y) : Progresses c alloc := by
  subst i
  have paired : Paired (freeStorage l b.storage.allocation) ((words b).disposed mem) :=
    ⟨c.paired.attempts,c.paired.owners,c.paired.released,congrArg (·-b.storage.capacity) c.paired.held⟩
  apply next (dst := y) c read site raw rfl (actual.trans (finished has)) ok.2 (by simp) (kept read)
    (removed c.held _ _) rfl paired

theorem drop (site : w.proc.code[pc]? = some (.step (.drop i) y n))
    (read : At w pc (.drop i symbol (Vive.C.label y))) (ok : closes w pc i y) : Progresses c alloc := by
  obtain ⟨b,got⟩ := receive c ok.1
  apply dispose c site read got _ rfl rfl ok
  simp [runOp,got.live,logical,Buffer.release,bind,Except.bind,pure,Except.pure]

theorem releaseEmpty (site : w.proc.code[pc]? = some (.step (.releaseEmpty i) y n))
    (read : At w pc (.releaseEmpty i (Vive.C.label y) (some (Vive.C.label n))))
    (ok : closes w pc i y) (fail : w.next n (w.row pc)) : Progresses c alloc := by
  obtain ⟨b,got⟩ := receive c ok.1
  have len := got.valid.count
  by_cases empty : b.values.size = 0
  · apply dispose c site read got _ _ rfl ok
    · simp [runOp,got.live,logical,words,Buffer.owner,Buffer.data,Buffer.disposed,empty,bind,Except.bind,pure,Except.pure]
    · simp [Vive.C.Mapped.Vectors.Operation.execute,got.found,len,empty]
  · apply refusal c read site _ _ fail
    · simp [runOp,got.live,logical,words,Buffer.owner,Buffer.data,empty,bind,Except.bind,pure,Except.pure]
    · simp [Vive.C.Mapped.Vectors.Operation.execute,got.found,len,empty]

end ViveProofs.ABI.Mapped.Vectors
