-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Resources.Public
import Vive.C.Resources.Runs.Store

/-! A sparse destructor tests occupancy at the physical index before
entering its ordinary child. The parsed membership helpers recover
the represented mask from the supplied metadata bytes. The release
and snapshot order then follows the same reverse traversal as Core. -/
namespace ViveProofs.ABI.Resources.Runs

open Vive.Core
open Vive.Compiler.Rendered (Request)
open Vive.Compiler.Rendered.Resources (runs sparse selection inspectAllWith)
open Vive.C.Resources (Payload)
open Vive.C.Resources.Runs (Backing Encoded)
open Vive.C.Resources.Metadata (Order)
open Vive.C.Mapped.Owners (Ledger)
open ViveProofs.ABI.Mapped.Owners (Paired)
variable {files : Vive.Source.Files} {root : String} {ty : Ty} {req : Request}

abbrev File (files : Vive.Source.Files) (root : String) (req : Request) (ty : Ty) :=
  Resources.File files root req ty runs

def verifyFiles := Resources.verifyWith sparse

theorem of_selection (compiled : Vive.Compiler.fromFiles files = .ok source)
    (selected : source.reachableNamed root = .ok (graph,names)) (ready : req.prepare graph root = .ok e)
    (issued : req.emit source root = .ok product)
    (ok : (inspectAllWith (sparse (Vive.C.Resources.read product.unit.declarations) e.lowering)).all (·.checked.isOk))
    (mem : ty ∈ selection e.lowering) :
    ∃ f : File files root req ty, f.product = product ∧ f.entry = e :=
  Resources.of_inspection compiled selected ready issued _ ok mem

def run (out : Result Vive.C.Export) (text : String) (order : Order) (backing : Backing)
    (name sym : String) (x : Payload) := do
  let p ← out.toOption
  Vive.C.Resources.Runs.steps text (Vive.C.Resources.read p.unit.declarations) order backing name sym x

variable (f : File files root req ty) {order : Order} {backing : Backing} {raw x : Payload}
variable (rt : Vive.C.Resources.Runs.checked header) (stores : Vive.C.Resources.Header.Checked header)
variable (provided : Encoded (Vive.C.Resources.read f.product.unit.declarations)
    (f.entry.lowering.layout.ctype ty) (f.entry.lowering.layout.dropName ty) order backing raw x)
variable (rep : Represents f.dtor.checked.shape x value)
include rt stores provided rep

theorem File.steps :
    run (req.emit f.source root) header order backing (f.entry.lowering.layout.ctype ty)
      (f.entry.lowering.layout.dropName ty) raw = some (x.cleared,x.trace) := by
  have input_ := Vive.C.Resources.Runs.prepared rt provided
  simp only [run,f.issued,Except.toOption,Vive.C.Resources.Runs.steps,stores.parsed,Vive.C.Resources.Header.links,
    Option.bind_eq_bind,Option.bind,f.dtor.checked.destructor,input_]
  exact rep.performs

omit rt stores provided rep

def dispose (out : Result Vive.C.Export) (text : String) (observe : Bool) (order : Order) (backing : Backing)
    (name sym : String) (x : Payload) (book : Ledger) := do
  let api ← Vive.C.Mapped.Owners.Runtime.Parser.library observe text
  let (cleared,xs) ← run out text order backing name sym x
  return (cleared,← Vive.C.Resources.Trace.replay api.link book xs)

include rt stores provided rep

theorem File.disposes (helper : Vive.C.Mapped.Owners.Runtime.Checked observe header) (before : Paired book mem) :
    dispose (req.emit f.source root) header observe order backing (f.entry.lowering.layout.ctype ty)
      (f.entry.lowering.layout.dropName ty) raw book = some (x.cleared,applied book x.trace) ∧
        Paired (applied book x.trace) (Reference.release value mem) := by
  refine ⟨?_,paired rep before⟩
  have ran := File.steps f rt stores provided rep
  simp [dispose,helper.read,ran,Mapped.Owners.Header.linked helper,replay]

end ViveProofs.ABI.Resources.Runs
