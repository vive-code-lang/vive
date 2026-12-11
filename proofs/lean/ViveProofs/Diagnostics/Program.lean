-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources.Files
import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Core.Reference.Scheduler
import ViveProofs.Diagnostics.Source
import ViveProofs.Diagnostics.Alignment

/-! Check the actual graph produced for the captured input and host
    entry. The coverage reader can keep the original concrete symbols;
    the Reference host uses the specializer's returned symbol table. -/
namespace ViveProofs.Diagnostics
open Vive.Core Reference Reference.Machine Vive.Compiler.Correspondence

/-- Keep the instance names returned by the host runner's actual
    specialization. `Report.host` identifies its graph projection. -/
def lowerKeysNamed (p : Checked) (name : String) := do
  KeyLower.lowerInstances p name (← KeyLower.concreteInstances p name) false

structure Report (files : Vive.Source.Files) (root : String) where
  input : Checked
  loaded : Vive.Compiler.fromFiles files = .ok input
  specialized : Checked
  named : Selection.Names
  resolved : lowerKeysNamed input root = .ok (specialized,named)
  catalog : Catalog
  retained : catalog = fileCatalog files input
  selection : Selection.Validation (Selection.standalone input) input specialized.declineAssembly named root
  translation : Whole.Certificate catalog selection
  locations : Certificate translation
  origins : Origins files selection

def Report.graph (c : Report files root) := c.specialized.declineAssembly

/-- Certify an entry whose reached faults all come from explicit source
    instructions. The original, instantiated and expanded bodies are
    read from the same snapshot. -/
def certify (files : Vive.Source.Files) (root : String) : Result (Report files root) := do
  match loaded : Vive.Compiler.fromFiles files with
  | .error e => throw e
  | .ok input =>
    match resolved : lowerKeysNamed input root with
    | .error e => throw e
    | .ok (specialized,named) =>
      let sel ← Selection.validate (Selection.standalone input) input specialized.declineAssembly named root
      let translation ← Whole.certify (fileCatalog files input) sel
      let locations ← check translation
      let original ← checkOrigins files sel
      return ⟨input,loaded,specialized,named,resolved,_,rfl,sel,translation,locations.down,original.down⟩

theorem Report.host (c : Report files root) : lowerKeys c.input root = .ok c.specialized := by
  obtain ⟨_,instances,made⟩ := Result.bind_ok c.resolved
  simp [lowerKeys,instances,made,bind,Except.bind,pure,Except.pure]

/-- The original procedure, its source occurrence and the actual
    faulting invocation that produced this message. -/
def Explained (c : Report files root) (policy : RunPolicy) (oracle : Provider.Oracle σ) (args : Slots)
    (initial : Memory) (start : σ) (message : String) (after : Memory) (final : σ) :=
  ∃ actual declared f ks g ls before, c.graph.findProc? root = some actual ∧
    c.selection.meaning.findProc? root = some declared ∧
    Fault c.graph actual policy oracle args initial start f ks before after final ∧
    Fault c.selection.meaning declared policy oracle args initial start g ls before after final ∧
    workers (.next g ls before) = workers (.next f ks before) ∧ g.slots = f.slots ∧
    message = (siteAt f.proc f.pc).message ∧ Nonempty (Origin files c.input c.named f.proc f.pc g.pc)

/-- Every serial provider execution that reports a fault reaches the
    matched original PC with the same call chain. The message contains
    the location of an explicit source fault in its declaring body. -/
theorem Report.explains (c : Report files root) (entry : c.graph.findProc? root = some proc)
    (issued : Provider.Execution c.graph policy oracle (frame proc args) [] m start (.fault msg) n final) :
    Explained c policy oracle args m start msg n final := by
  obtain ⟨f,ks,before,fault,location⟩ := fault_iff.mp issued
  obtain ⟨_,decl,_,hit,_⟩ := c.selection.backward.lookup root c.selection.backward.rootMem
  obtain ⟨g,ls,original,chain,slots,written⟩ := c.origins.explains entry hit fault
  exact ⟨proc,decl,f,ks,g,ls,before,entry,hit,fault,original,chain,slots,location,written⟩

/-- For any initial memory and fuel, an actual execution with a fault
    has that same explanation. The premise is the result of Machine.exec. -/
theorem Report.exec (c : Report files root) (entry : c.graph.findProc? root = some proc)
    (issued : Machine.exec c.graph policy fuel (frame proc args) [] m = .ok (.fault msg,n)) :
    Explained c policy Provider.closed args m () msg n () :=
  c.explains entry (Provider.Execution.of_exec issued)

/-- The callable runner exposes the same fault in its serial dispatch. -/
theorem Report.callable (c : Report files root) (entry : c.graph.findProc? root = some proc)
    (serial : c.graph.procs.any Capabilities.usesSchedule = false)
    (issued : Scheduler.callable c.graph proc args policy fuel m = .ok (.fault msg,n)) :
    Explained c policy Provider.closed args m () msg n () :=
  c.exec entry (by simpa [Scheduler.callable,serial] using issued)

end ViveProofs.Diagnostics
