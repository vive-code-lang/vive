-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Layout.Output

namespace ViveProofs.Scheduling.Lexical.Host.Layout
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical
open ViveProofs.Scheduling.Admission (Declarations Origin)

class Interface (α : Type) where
  declarations : α → Declarations

instance : Interface Declarations := ⟨id⟩

variable {α : Type} [Origin α] [Interface α] {src : α}

/-- Input and output conventions come from the retained source
    interface. In a split result the tag selects an exit and only
    successful output fields appear in the host report. -/
def interpret (src : α) (name : String) (xs : List HostInput) (n : Nat)
    (policy : RunPolicy := {}) : Option (RunReport × Array ByteArray) := do
  let d ← (declared (Interface.declarations src) name).toOption
  present (fun v m => report d v m) (.ok (Origin.program src)) name #[] xs n policy

structure Verified (src : α) (input : Checked) (name : String) (nominal := false) where
  signature : Signature
  source : declared (Interface.declarations src) name = .ok signature
  check : Host.Certificate (.ok src) (.ok input) name name nominal signature.encoding
  fields : agrees signature check.lexical.entry.proc.decl

def check (entry : Target input name) (src : α) (nominal := false) :
    Result (Verified src input name nominal) :=
  match ok : declared (Interface.declarations src) name with
  | .error why => .error why
  | .ok signature => do
    let c ← Host.check entry (.ok src) name nominal signature.encoding
    if matched : agrees signature c.lexical.entry.proc.decl then return ⟨signature,ok,c,matched⟩
    throw "the public result names or exits differ from the source interface"

def certify (src : α) (input : Checked) (name : String) (nominal := false) :
    Result (Verified src input name nominal) := do
  check (← prepare input name) src nominal

private theorem expose (s : Signature) (pool : Array (Array UInt8)) (v : Option Packet) (m : Memory) :
    report s v ((Relocation.prepend (pool.map ByteArray.mk)).mem m) pool.size = report s v m := by
  simp [report,Relocation.prepend,Nat.add_sub_cancel_left]

theorem interpreted (c : Verified src input name nominal)
    (valid : nominal → accepted (.ok (Origin.program src)) name xs) :
    (∃ n, runHostObserved input name xs n policy = .ok result) ↔
      (∃ n, interpret src name xs n policy = some result) := by
  let full := fun v m => report c.signature v m c.check.graph.byteData.size
  have matches_ : Publishes c.check full := fun out => reported_iff c.check.lexical.entry.valid.abi out c.fields
  have ext_ n : present full (.ok (Origin.program src)) name c.check.graph.byteData xs n policy =
      interpret src name xs n policy := by
    simp only [interpret,c.source,Except.toOption,bind,Option.some_bind]
    exact external _ _ (expose c.signature c.check.graph.byteData)
  have h := publishes (policy := policy) (out := result) c.check matches_ valid
  change (∃ n, runHostObserved input name xs n policy = .ok result) ↔
    (∃ n, present full (.ok (Origin.program src)) name c.check.graph.byteData xs n policy = some result) at h
  simpa only [ext_] using h

theorem public_iff (c : Verified src input name) :
    (∃ n, runHostObserved input name xs n policy = .ok result) ↔
      (∃ n, interpret src name xs n policy = some result) := interpreted c (by simp)

/-- Shared package interfaces mark their inputs as checked. The
    raw host entry receives the physical words directly. Package
    execution can establish this premise through the published
    entry ranges before invoking the worker.
    See `Guards.rejected_eq` and `Guards.invoke_iff`. -/
theorem nominal_iff (c : Verified src input name true) (valid : accepted (.ok (Origin.program src)) name xs) :
    (∃ n, runHostObserved input name xs n policy = .ok result) ↔
      (∃ n, interpret src name xs n policy = some result) := interpreted c (fun _ => valid)

end ViveProofs.Scheduling.Lexical.Host.Layout
