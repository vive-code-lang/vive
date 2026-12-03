-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Manifest.Codec
import ViveProofs.Scheduling.Lexical.Host.Guards.Command

namespace ViveProofs.Scheduling.Manifest
open Vive.Core Reference

open Vive.Compiler.Opt (ProbeABI)
open ViveProofs.Expressions.Packages (Text)
open Vive.Compiler.Package (WordContract referenceProgram invokeReference)
open ViveProofs.HostEntry.Budget (Exact exhausted)

structure Command (t : Text) (units : List Vive.Compiler.Package.Unit) (name : String) (ranges : List WordContract)
    extends Interface t units name where
  body : Lexical.Host.Guards.Verified source input name ranges

def Interface.verify (c : Interface t units name) (ranges : List WordContract) : Result (Command t units name ranges) := do
  return ⟨c,← Lexical.Host.Guards.certify c.source c.input name ranges⟩

def command (t : Text) (units : List Vive.Compiler.Package.Unit) (name : String) (ranges : List WordContract) :
    Result (Command t units name ranges) := do
  (← readInterface t units name).verify ranges

/-- Parse the command arguments against the document's interface
    and evaluate under its declared nominal domains. -/
def evaluate (t : Text) (name : String) (args : List String) (fuel : Nat) : Option Lean.Json := do
  let m ← t.read.toOption
  let abi ← (codec m name >>= fun s => s.bind name args).toOption
  Lexical.Host.Guards.interpret m name abi fuel

namespace Command
variable (c : Command t units name ranges)

private theorem result :
    evaluate t name args n = some output ↔
      ∃ abi, ProbeABI.prepare c.input {root := name,inputs := args} = .ok abi ∧
        Lexical.Host.Guards.interpret c.source name abi n = some output := by
  rw [c.prepared]
  simp only [evaluate,parse,c.read,bind,Except.bind,Except.toOption,Option.some_bind]
  cases codec c.source name with
  | error => simp
  | ok fmt => cases h : fmt.bind name args <;> simp [h]

include c in
theorem cost (source : evaluate t name args n = some output) :
    ∃ k, Exact (fun i => invokeReference units name args ranges i)
      (exhausted c.body.body.check.graph) output k := by
  obtain ⟨_,prep,source⟩ := (result c).mp source
  simp only [invokeReference,c.linked,bind,Except.bind]
  exact Lexical.Host.Guards.cost c.body prep source

include c in
/-- Rejection by an authored parameter domain produces its
    transported refusal before spending any execution budget. -/
theorem refusal (input : parse t name args = .ok abi) (bad : ¬Lexical.Host.accepted t.program name (Lexical.Host.Guards.inputs abi)) :
    invokeReference units name args ranges fuel = .ok abi.refused := by
  have typed : ¬Lexical.Host.Guards.permits c.source name (Lexical.Host.Guards.inputs abi) := by
    rw [Lexical.Host.Guards.permits_iff]
    change ¬Lexical.Host.accepted (.ok c.source.program) name _
    simpa [Text.program,c.read,Except.map] using bad
  simp only [invokeReference,c.linked,bind,Except.bind]
  exact Lexical.Host.Guards.refusal c.body (c.prepared.trans input) typed

include c in
/-- Every string argument, including an out-of-domain number,
    uses the manifest's codec and range decision. A result of
    that lexical evaluation is exactly a finite command result. -/
theorem invoke_iff :
    (∃ k, invokeReference units name args ranges k = .ok output) ↔ ∃ n, evaluate t name args n = some output := by
  constructor
  · rintro ⟨k,ok⟩
    simp only [invokeReference,c.linked,bind,Except.bind] at ok
    obtain ⟨abi,n,prep,source⟩ := (Lexical.Host.Guards.reference_iff c.body).mp ⟨k,ok⟩
    exact ⟨n,(result c).mpr ⟨abi,prep,source⟩⟩
  · rintro ⟨n,source⟩
    obtain ⟨k,bound⟩ := c.cost source
    exact ⟨k,bound.at⟩

end Command

end ViveProofs.Scheduling.Manifest
