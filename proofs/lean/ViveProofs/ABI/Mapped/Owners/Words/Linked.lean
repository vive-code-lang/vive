-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Words.Comparison
import ViveProofs.ABI.Mapped.Owners.Words.Ranges
import ViveProofs.ABI.Mapped.Owners.Link

/-! Evaluate the complete issued public word tuple and all its
allocation, range and arithmetic helpers from the supplied runtime
header. A single observation profile selects the owner layout. -/
namespace ViveProofs.ABI.Mapped.Owners.Words

open Vive.Core Native.MappedC.Bodies Reference Reference.Machine
open Vive.C.Mapped
open Vive.C.Mapped.Body (Space Cells)
open Vive.C.Mapped.Owners (Allocator Ledger)
open Vive.C.Scalar (TupleAdapter TupleResult Destinations Store)
open Vive.Compiler.Rendered.Owners (Form Image)
open Vive.Compiler.ValueABI (entryArgs)
open Vive.Compiler.ValueABI.Rendered (Schema)
open ABI.Mapped.Bodies (Holds)

open Vive.C.Scalar (Helpers)
open Vive.C.Scalar.Header (Profile)
open Vive.Compiler.Rendered (Request)
variable {s : Schema} {graph : Checked} {name : String} {style : Bool} {output : Result Vive.C.Export}
variable (im : Image s graph name style output)
variable {xs : List UInt64} {dst : Destinations} {caller : Store} {policy : RunPolicy}
variable {alloc : Allocator} {mem : Memory} {fuel : Nat}


theorem definitions : output = .ok im.product ∧
    Exports.Occurs im.text im.product.code ∧ Vive.C.Scalar.Parser.Tuple.parse im.text = some (wrapper im) ∧
    ∃ text, Exports.Occurs text im.product.code ∧
      Body.Parser.parse text (Body.products im.product.unit.declarations) = some (context im).worker := by
  obtain ⟨text,member,parsed⟩ := worker_text im.selected.body.cert.selected
  exact ⟨im.emitted,Exports.inUnit _ (List.mem_of_getLast? im.last),im.public_.parsed,text,Exports.inUnit _ member,parsed⟩

theorem workers (selected : w ∈ im.selected.body.cert.workers) :
    ∃ text, Exports.Occurs text im.product.code ∧
      Body.Parser.parse text (Body.products im.product.unit.declarations) = some w.worker := by
  obtain ⟨_,_,found⟩ := List.mem_filterMap.mp selected
  obtain ⟨text,member,read⟩ := worker_text found
  exact ⟨text,Exports.inUnit _ member,read⟩

def run (raw : Result Vive.C.Export) (profile : Profile) (bits : Bits) (observe : Bool) (text : String)
    (hints : Helpers) (xs : List UInt64) (dst : Destinations) (caller : Store) (alloc : Allocator) (fuel : Nat) :
    Option Result_ := do
  let product ← raw.toOption
  let ranges ← Vive.C.Views.Runtime.Parser.library profile.clang text
  let api ← Vive.C.Mapped.Owners.Runtime.Parser.library observe text
  let choices ← Vive.C.Scalar.Header.readLibrary profile text
  let scans ← Vive.C.Scalar.Header.Counters.read bits text
  Vive.C.Mapped.Owners.words product xs dst caller alloc fuel {api.link with vector := Vectors.Library.read text} (scans.link (choices.link hints.known) 64)
    (ranges.link hints)

variable (rt : Runtime profile bits observe header) (hints : Helpers)
include rt hints

theorem linked :
    run output profile bits observe header hints xs dst caller alloc fuel =
      Vive.C.Mapped.Owners.words im.product xs dst caller alloc fuel := by
  have seen : output.toOption = some im.product := congrArg Except.toOption im.emitted
  have values := Renderer.Header.runtime_link rt.borrowed.choices rt.borrowed.scans (Nat.le_refl 64) hints.known
  simp only [run,seen,rt.borrowed.choices.parsed,rt.borrowed.scans.parsed,rt.owners.read,rt.borrowed.ranges.parsed,
    Option.bind_eq_bind,Option.bind,Vectors.Library.linked rt.sizes rt.frees,Header.linked rt.owners,values]
  exact call_ranges (Renderer.Views.Runtime.linked rt.borrowed.ranges hints) im

theorem linked_refusal (bad : ¬Tuple.DestinationsOK (wrapper im) dst) :
    run output profile bits observe header hints xs dst caller alloc fuel = some (Tuple.declined style s.width caller,{}) := by
  rw [linked im rt hints]
  exact refusal im bad

variable (ok : Tuple.DestinationsOK (wrapper im) dst) (objects : Tuple.Objects (wrapper im) dst caller)
variable (empty : Paired {} mem) (size : xs.length = s.arity)
variable (sync : ∀ fuel, Synchronized im policy alloc xs fuel)
include ok objects empty size sync


theorem linked_iff :
    Returns im xs policy mem pk stats ↔
      ∃ fuel out, run output profile bits observe header hints xs dst caller alloc fuel = some out ∧
        Reply style s.width dst caller out pk stats := by
  simp only [linked im rt hints]
  exact answers_iff im ok objects empty size sync

omit rt hints ok objects empty size sync

structure File (files : Vive.Source.Files) (name : String) (req : Request) where
  input : Checked
  built : Vive.Compiler.fromFiles files = .ok input
  graph : Checked
  selected : ∃ names, input.prepareRoots name = .ok (graph,names)
  arity : Nat
  width : Nat
  image : Image (.framed arity width) graph name (req.options.valueRoots.contains req.symbol) (req.emit input name)

def verifyFiles (files : Vive.Source.Files) (name : String) (req : Request := {symbol := "vive_entry"}) :
    Result (File files name req) := do
  let ⟨p,compiled⟩ ← ABI.Inputs.get (Vive.Compiler.fromFiles files)
  let ⟨(g,names),chosen⟩ ← ABI.Inputs.get (p.prepareRoots name)
  let q ← g.procedure name
  let n := q.decl.args.countP (·.live)
  let k := q.decl.args.length - n
  let im ← Vive.Compiler.Rendered.Owners.read (.framed n k) g name (req.options.valueRoots.contains req.symbol)
    (req.emit p name) (req.candidate g name)
  return ⟨p,compiled,g,⟨names,chosen⟩,n,k,im⟩

end ViveProofs.ABI.Mapped.Owners.Words
