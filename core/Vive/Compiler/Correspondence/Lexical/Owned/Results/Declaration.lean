-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Select
import Vive.Compiler.Correspondence.Lexical.Results.Source

/-!
# Result guarantees for the original value declaration

The accepted public suffix has the source declaration's width.
For copyable types it is exactly a packet of words satisfying
the shared mathematical result predicate. For stored types,
the payload is interpreted in its declared nominal schema. A
typed profile also describes the returned view and edit grants.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

theorem Certificate.grants (cert : Certificate p name provider) (typed : cert.typed = true)
    (initial : cert.inputs own args) (given : Supplied p supply provider own)
    (run : Exact.Produces p supply name args m h bit out n k) : Agrees cert.header.grants own out := by
  have facts := cert.valid given initial run
  unfold Header.spec at facts
  rw [typed] at facts
  cases bit
  · exact facts
  · exact (List.forall_mem_cons.mp facts).2

theorem Certificate.role (cert : Certificate p name provider) (typed : cert.typed = true)
    (input : cert.inputs own args) (given : Supplied p supply provider own)
    (run : Exact.Produces p supply name args m h bit out n k)
    (grant : field ∈ Exact.loans cert.src cert.header.frame)
    (spec : Schema.read cert.src.types p.records field.ty = .ok val) :
    val.accepts own out (argument cert.src.types field.mode field.ty) field.slot := by
  apply cert.grants typed input given run
  exact List.mem_filterMap.mpr ⟨field,grant,by simp [Header.parameter,spec,Except.toOption]⟩

namespace Selection

variable (cert : Selection p names name)

def copyable :=
  let src := cert.proof.src
  Marked.physical src.types src.fn.result = false ∧ src.types.isResource src.fn.result = false ∧
    (Lexical.Shape.read src.types src.fn.result).isOk

theorem supplied {supply : Supply σ} (h : cert.requirements supply own) : Supplied p supply cert.provider own := by
  rw [cert.chosen]
  exact h

theorem size (run : Exact.Produces p supply name args m h bit out n k) :
    out.size = cert.proof.header.frame.ports.tag + cert.proof.header.schema.width :=
  cert.proof.width cert.width run

theorem packet_of_payload (copy : cert.copyable) (good : cert.proof.accepts θ out)
    (width : out.size = cert.proof.header.frame.ports.tag + cert.proof.header.schema.width) :
    ∃ ws, out.toList.drop (p.contracts name).first = ws.map wrapped ∧
      Lexical.Results.Holds (Lexical.Shape.read cert.proof.src.types cert.proof.src.fn.result) ws := by
  obtain ⟨free,ordinary,available⟩ := copy
  cases ann : Lexical.Shape.read cert.proof.src.types cert.proof.src.fn.result with
  | error _ => rw [ann] at available; contradiction
  | ok shape =>
    have same : cert.proof.header.schema = Schema.copy shape :=
      Except.ok.inj (cert.proof.header.result.symm.trans (Schema.read_copy free ordinary ann))
    unfold Certificate.accepts at good
    rw [same] at good width
    obtain ⟨ws,eq,valid⟩ := (Schema.copied _).mp good
    rw [suffix out (len := shape.width) width] at eq
    exact ⟨ws,by rwa [cert.width.1],shape,rfl,valid⟩

theorem packet (copy : cert.copyable) (input : cert.proof.inputs θ args) (response : cert.requirements supply θ)
    (run : Exact.Produces p supply name args m h true out n k) :
    ∃ ws, out.toList.drop (p.contracts name).first = ws.map wrapped ∧
      Lexical.Results.Holds (Lexical.Shape.read cert.proof.src.types cert.proof.src.fn.result) ws :=
  cert.packet_of_payload copy (cert.payload input response run) (cert.size run)

theorem unconstrained (plain : cert.mode = .arbitrary) (open_ : cert.proof.typed = false)
    (run : Exact.Produces p supply name args m h true out n k) : cert.proof.accepts θ out := by
  have input : cert.proof.inputs θ args := by simp [Certificate.inputs,Header.spec,open_,Agrees,Profile.holds]
  exact cert.payload input (cert.any plain) run

end Selection

end Vive.Compiler.Correspondence.Lexical.Owned.Results
