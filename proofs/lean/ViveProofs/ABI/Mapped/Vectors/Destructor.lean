-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Words.Linked
import Vive.C.Resources.Callee

/-! The named drop inside a selected worker resolves to a word-vector
destructor in the same issued unit. Its linked execution frees the
original reservation and clears the descriptor, for any live prefix. -/
namespace ViveProofs.ABI.Mapped.Vectors

open Vive.C.Resources
open Vive.C.Mapped.Vectors (Dense)
open Vive.Compiler.Rendered.Owners (Image)
open Vive.Core.Native.MappedC.Bodies (Context)
open Vive.Core (Checked)
open Vive.Compiler.ValueABI.Rendered (Schema)
open Vive.C.Mapped.Owners (Ledger Helpers)
open Vive.C.Mapped.Body (Block)

def payload (b : Dense) : Payload := .storage b.storage (.ofList (b.values.toList.map Payload.word))

theorem destroys (api : Helpers) (book : Ledger) (b : Dense) (live : b.Valid) :
    (Plan.store .buffer none .done).execute api (payload b) book =
      some (payload ⟨b.storage.cleared,#[]⟩,freeStorage book b.storage.allocation) := by
  have kind : b.storage.kind = .buffer := by simp [Storage.kind,live.phase,Phase.kind]
  simp [Plan.execute,Plan.follow,payload,kind,Storage.dispose,retire,Storage.atFree,
    Trace.replay,Release.record,Payloads.ofList,guard]

variable {s : Schema} {graph : Checked} {name : String} {style : Bool} {output : Vive.Core.Result Vive.C.Export}
variable (im : Image s graph name style output)

theorem issued_drop (member : w ∈ im.selected.body.cert.workers)
    (call : (pc,Block.owner (.vector (.drop src symbol afterLabel))) ∈ w.worker.blocks) :
    (Vive.C.Resources.read im.product.unit.declarations).plan "vv_buffer" symbol = some (.store .buffer none .done) := by
  obtain ⟨_,_,parsed⟩ := Owners.Words.workers im member
  exact Vive.C.Mapped.Body.Parser.vector_drop parsed call

theorem linked_drop (member : w ∈ im.selected.body.cert.workers)
    (call : (pc,Block.owner (.vector (.drop src symbol afterLabel))) ∈ w.worker.blocks)
    (rt : Owners.Runtime profile bits observe header) (b : Dense) (live : b.Valid) (book : Ledger) :
    (Callee.mk "vv_buffer" (some symbol)).link im.product.unit.declarations header observe (payload b) book =
      some (payload ⟨b.storage.cleared,#[]⟩,freeStorage book b.storage.allocation) := by
  have body := issued_drop im member call
  simp only [Callee.link,rt.owners.read,rt.vectors.frees.parsed,Header.links,Option.bind_eq_bind,Option.bind,Callee.invoke,Callee.plan,body]
  exact destroys _ book b live

end ViveProofs.ABI.Mapped.Vectors
