-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources.Packages
import ViveProofs.Scheduling.Lexical.Host.Guards.Command

namespace ViveProofs.Scheduling.Lexical.Host.Guards

open Vive.Core
open Vive.Compiler (HostCall)
open Vive.Compiler.Package (WordContract Admitted referenceProgram runReference invokeReference clientSignatures entryRanges)
open Vive.Compiler.Correspondence (packageCatalog)

abbrev Units := List Vive.Compiler.Package.Unit

/-- Read the row the package driver publishes under entryRanges.
    In the command request an absent row becomes an empty list. -/
def emitted (unit : Admitted) (name : String) : Result (List WordContract) :=
  let table := entryRanges (clientSignatures unit.product.image) unit.sources.rules
  match table.getObjVal? name with
  | .error _ => .ok []
  | .ok v => Lean.fromJson? v

/-- The execution request supplies its selected units and entry
    ranges. The proof checks that exact row against the source
    parameter types of the linked root. -/
structure Request (read : Checked → ViveProofs.Scheduling.Admission.Declarations) (units : Units) (name : String) (ranges : List WordContract) where
  input : Checked
  prepared : referenceProgram units = .ok input
  body : Verified (read input) input name ranges

abbrev Linked (sources : List Admitted) (units : Units) (name : String) (ranges : List WordContract) :=
  Request (fun p => packageCatalog sources p units) units name ranges

def certifyLinked (sources : List Admitted) (units : Units) (name : String) (ranges : List WordContract) :
    Result (Linked sources units name ranges) :=
  match prepared : referenceProgram units with
  | .error why => .error why
  | .ok input => do
    let v ← certify (packageCatalog sources input units) input name ranges
    return ⟨input,prepared,v⟩

def Source (sources : List Admitted) (units : Units) (name : String) (args : List String) (output : Lean.Json) :=
  ∃ input abi n, referenceProgram units = .ok input ∧ HostCall.prepare input name args = .ok abi ∧
    interpret (packageCatalog sources input units) name abi n = some output

private theorem launch (c : Linked sources units name ranges) (k : Nat) :
    invokeReference units name args ranges k = runReference c.input name args ranges k := by
  simp [invokeReference,c.prepared,bind,Except.bind]

/-- The actual package command, after parsing its request, shares
    the input/output codec with the source model. Range rejection
    and execution are specified by the logical source interface. -/
theorem invoke_iff (c : Linked sources units name ranges) :
    (∃ k, invokeReference units name args ranges k = .ok output) ↔ Source sources units name args output := by
  simp only [launch c]
  rw [reference_iff c.body]
  constructor
  · rintro ⟨abi,n,prepared,source⟩
    exact ⟨c.input,abi,n,c.prepared,prepared,source⟩
  · rintro ⟨p,abi,n,link,prep,source⟩
    cases Except.ok.inj (link.symm.trans c.prepared)
    exact ⟨abi,n,prep,source⟩

theorem invoked (c : Linked sources units name ranges) (done : invokeReference units name args ranges = .ok output) :
    Source sources units name args output := (invoke_iff c (args := args) (output := output)).mp ⟨100000,done⟩

theorem sharp (c : Linked sources units name ranges) (answer : Source sources units name args output) :
    ∃ k, ViveProofs.HostEntry.Budget.Exact (fun i => invokeReference units name args ranges i)
      (ViveProofs.HostEntry.Budget.exhausted c.body.body.check.graph) output k := by
  obtain ⟨_,abi,_,link,prep,h⟩ := answer
  cases Except.ok.inj (link.symm.trans c.prepared)
  simp only [launch c]
  exact cost c.body prep h

end ViveProofs.Scheduling.Lexical.Host.Guards
