-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Public
import ViveProofs.ABI.Mapped.Owners.Runtime.Acquire
import ViveProofs.ABI.Mapped.Host.Runtime

/-! Link the private owner worker to the same header used by the
public range and scalar helpers. Its application-facing report
includes allocator attempts, released identities and held elements. -/
namespace ViveProofs.ABI.Mapped.Owners

open Vive.Core Native.MappedC.Bodies Native.MappedC.Owners
open Reference Reference.Machine
open Vive.C.Mapped
open Vive.C.Mapped.Body (Cells Space Point Block)
open Vive.C.Mapped.Owners (Flavor Buffer Data Ledger Allocator)
open ABI.Mapped.Bodies (Holds Rep)

open Vive.C.Scalar (Store)
open Vive.C.Scalar.Header (Profile)
open Vive.Compiler.Rendered (Request)
open Vive.Compiler.Rendered.Host.Owners (Image)
variable {input : Checked} {name : String} {req : Request} {e : Export input name req issued_}
variable {heap : Heap} {space : Space} {caller : Store} {policy : RunPolicy} {alloc : Allocator}
abbrev Bits := Vive.C.Scalar.Header.Counters.Profile

structure Runtime (profile : Profile) (bits : Bits) (observe : Bool) (text : String) where
  borrowed : Host.Runtime profile bits text
  owners : Vive.C.Mapped.Owners.Runtime.Checked observe text
  sizes : Vive.C.Resources.Growth.checked text
  frees : Vive.C.Resources.Header.Checked text

def runtime? (profile : Profile) (bits : Bits) (observe : Bool) (text : String) :
    Option (Runtime profile bits observe text) := do
  if h : Vive.C.Resources.Growth.checked text then
    return ⟨← Host.runtime? profile bits text,← Vive.C.Mapped.Owners.Runtime.inspect? observe text,h,← Vive.C.Resources.Header.inspect? text⟩
  else none

def linked (e : Export input name req issued_) (profile : Profile) (bits : Bits) (observe : Bool) (text : String)
    (hints : Vive.C.Scalar.Helpers) (heap : Heap) (space : Space) (caller : Store) (alloc : Allocator) (fuel : Nat) :
    Option Result_ := do
  let api ← Vive.C.Mapped.Owners.Runtime.Parser.library observe text
  let choices ← Vive.C.Scalar.Header.readLibrary profile text
  let scans ← Vive.C.Scalar.Header.Counters.read bits text
  run e.product e.image.args text profile.clang hints heap space caller alloc fuel {api.link with vector := Vectors.Library.read text}
    (scans.link (choices.link hints.known) 64)

theorem linked_eq {hints : Vive.C.Scalar.Helpers} (rt : Runtime profile bits observe text) :
    linked e profile bits observe text hints heap space caller alloc fuel =
      run e.product e.image.args text profile.clang hints heap space caller alloc fuel := by
  have values := Renderer.Header.runtime_link rt.borrowed.choices rt.borrowed.scans (Nat.le_refl 64) hints.known
  simp [linked,rt.borrowed.choices.parsed,rt.borrowed.scans.parsed,rt.owners.read,Vectors.Library.linked rt.sizes rt.frees,Header.linked rt.owners,values]
  rfl

theorem linked_packet_iff (rt : Runtime profile bits observe text) (hints : Vive.C.Scalar.Helpers)
    (sized : e.loans.Sized heap) (ok : e.loans.Admitted heap) (im : Image e)
    (inputs : Host.initial im.toHead space heap xs)
    (objects : ¬e.byValue → Tuple.Writable (e.wrapper.destinations heap) caller e.image.count)
    (sync : Synchronized e policy alloc heap space fuel) :
    (∃ r bs, runHostObserved input name xs fuel policy = .ok (r,bs) ∧ Host.packet r = pk ∧ observed r = stats) ↔
    ∃ result, linked e profile bits observe text hints heap space caller alloc fuel = some result ∧
      Reply e.byValue e.image.count (e.wrapper.destinations heap) caller result pk stats := by
  rw [linked_eq rt]
  exact packet_iff rt.borrowed.ranges hints sized ok im inputs objects sync

structure Files (files : Vive.Source.Files) (name : String) (req : Request) where
  captured : Mapped.Document files name req
  image : Image captured.issued

def verifyFiles (files : Vive.Source.Files) (name : String) (req : Request := {symbol := "vive_entry"}) :
    Result (Files files name req) := do
  let captured ← Mapped.document files name req
  return ⟨captured,← Vive.Compiler.Rendered.Host.Owners.inspect captured.issued⟩

end ViveProofs.ABI.Mapped.Owners
