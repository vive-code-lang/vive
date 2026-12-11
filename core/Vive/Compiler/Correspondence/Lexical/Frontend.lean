-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Files
import Vive.Surface.Frontend
import Vive.Compiler.Correspondence.Lexical.Module
import Vive.Compiler.Correspondence.Lexical.Link
import Vive.Source.Module.Values
import Vive.Surface.ModuleGraph.Traversal

/-! Connect an independently resolved lexical module to a selected
    graph. Physical name plans and suggested locations are inputs to
    validation. Evaluation of the source uses the original linked
    function names from the checked module. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core (Checked CheckedProc Result)
open Core.Reference

def resolveText (text : String) (path := "<source>") : Result Surface.Frontend := do
  let parsed ← Surface.parseModule path text
  Surface.Frontend.admit (Surface.ModuleGraph.single path text parsed)

def resolveFiles (files : Vive.Source.Files) : Result Surface.Frontend := do
  let some (file,text) := files.texts.head? | throw "missing entry document"
  match files.surfaceCaptures[file]? with
  | some saved => files.admitValues (← Surface.ModuleGraph.restore saved (files.lexicalTexts.insertMany files.texts))
  | none => resolveText text file

def Program.resolved (source : Result Surface.Frontend) : Result Program :=
  source.map fun front => ofModule front.checked

def Program.fromText (text : String) := resolved (resolveText text)
def Program.fromFiles (files : Vive.Source.Files) := resolved (resolveFiles files)

private abbrev Plan := Surface.CheckedFunction → CheckedProc → Result Hints

private def verifier (m : Surface.CheckedModule) (plan : Plan) : Verifier (Program.ofModule m) where
  read := fun key =>
    match h : findFunction m key with
    | none => .error s!"missing source procedure '{key}'"
    | some f =>
      match r : Procedure.read m.types f with
      | .error why => .error why
      | .ok proc => .ok (⟨⟨proc,some⟩,Program.ofModule_iff.mpr ⟨f,proc,h,r,rfl⟩⟩,plan f)
  calls := fun key => (findFunction m key).elim [] (Verifier.targets · some)
  size := m.functions.size

structure ModuleCertificate (m : Surface.CheckedModule) (graph : Checked) (name target : String) (form := Interface.scalar) where
  fn : Surface.CheckedFunction
  lookup : findFunction m name = some fn
  symbol : String → String
  checked : Validation (Program.ofModule m) graph symbol name target form

def certifyModule (m : Surface.CheckedModule) (plan : Plan) (symbol : String → String)
    (graph : Checked) (name target : String) (form := Interface.scalar) : Result (ModuleCertificate m graph name target form) := do
  match h : findFunction m name with
  | none => throw s!"missing source procedure '{name}'"
  | some fn => return ⟨fn,h,symbol, ← (verifier m plan).certify graph symbol name target form⟩

def frontendHints (f : Surface.Frontend) (named : Selection.Names) (targets : Std.HashMap String String := {}) : Result (Plan × (String → String)) := do
  let (layouts,_) ← f.physical targets
  let symbol := fun key => physical named ((layouts[key]?.map (·.name)).getD key)
  let plan := fun (fn : Surface.CheckedFunction) => hints {
    types := f.checked.types, fn, names := {}, layouts, providers := f.providers
    operands := f.toPipeline.operandTemps fn.decl.name.text }
  return (plan,symbol)

def certifyFrontend (f : Surface.Frontend) (graph : Checked) (named : Selection.Names) (name target : String) (form := Interface.scalar) :
    Result (ModuleCertificate f.checked graph name target form) := do
  let (plan,symbol) ← frontendHints f named
  certifyModule f.checked plan symbol graph name target form

namespace ModuleCertificate

variable (c : ModuleCertificate m graph name target form)

theorem source : Procedure.read m.types c.fn = .ok c.checked.entry.defn.body := by
  obtain ⟨fn,proc,found,src,eq⟩ := Program.ofModule_iff.mp c.checked.entry.body
  rw [eq]
  cases Option.some.inj (found.symm.trans c.lookup)
  exact src

theorem emits_iff (arity : args.length = c.checked.entry.profile.arity) :
    (Program.ofModule m).produces name args value ↔ ∃ fuel slots,
      Machine.exec graph policy fuel (start c.checked.entry.proc args (resultWidth c.checked.entry.proc)) [] mem =
        .ok (.returned value.isSome slots,mem) ∧ emitted args.length (resultWidth c.checked.entry.proc) value slots := by
  rw [c.checked.width]; exact c.checked.emits_iff arity

variable (c : ModuleCertificate m graph name target)

theorem arity : c.checked.entry.profile.arity = c.fn.params.size :=
  c.checked.formOk.1.trans (Procedure.param_count c.source)

theorem exec_iff (arity : args.length = c.fn.params.size) :
    (Program.ofModule m).returns name args value ↔ ∃ fuel slots,
      Machine.exec graph policy fuel (start c.checked.entry.proc args) [] mem = .ok (.returned value.isSome slots,mem) ∧
      slots[args.length]? = some (value.map Value.word) :=
  c.checked.exec_iff (arity.trans c.arity.symm)

theorem execute_iff (arity : args.length = c.fn.params.size) :
    (∃ k trace, (Program.ofModule m).execute k (some name) args = some (trace,value)) ↔ ∃ fuel slots,
      Machine.exec graph policy fuel (start c.checked.entry.proc args) [] mem = .ok (.returned value.isSome slots,mem) ∧
      slots[args.length]? = some (value.map Value.word) :=
  c.checked.execute_iff (arity.trans c.arity.symm)

end ModuleCertificate

end Vive.Compiler.Correspondence.Lexical
