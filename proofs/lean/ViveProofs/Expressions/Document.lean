-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Frontend
import Vive.Compiler.Load
import Vive.Core.KeyLower

/-! Start with the authored text or captured files. Resolve the lexical
    module and evaluate its named declarations directly. On the target
    side use the ordinary compiler, root selection and Reference machine.
    A successful certificate relates these two runs for every input. -/
namespace ViveProofs.Expressions.Document

open Vive.Core Reference Vive.Compiler.Correspondence

def SourceReturns (source : Result Lexical.Program) (name : String) (args : List UInt64) (v : Option UInt64) :=
  ∃ program, source = .ok program ∧ program.returns name args v

def Interpreted (source : Result Lexical.Program) (name : String) (args : List UInt64) (v : Option UInt64) :=
  ∃ program budget trace, source = .ok program ∧ program.execute budget (some name) args = some (trace,v)

def WorkerReturns (graph : Checked) (q : CheckedProc) (args : List UInt64)
    (v : Option UInt64) (policy : RunPolicy) (mem : Memory) :=
  q.decl.args.length = args.length+1 ∧ ∃ fuel slots,
    Machine.exec graph policy fuel (Lexical.start q args) [] mem = .ok (.returned v.isSome slots,mem) ∧
    slots[args.length]? = some (v.map Value.word)

def CompiledReturns (compiled : Result Checked) (root : String) (args : List UInt64)
    (v : Option UInt64) (policy : RunPolicy) (mem : Memory) :=
  ∃ input graph names worker, compiled = .ok input ∧ input.prepareRoots root = .ok (graph,names) ∧
    graph.findProc? root = some worker ∧ WorkerReturns graph worker args v policy mem

structure Certificate (source : Result Vive.Surface.Frontend) (compiled : Result Checked) (root target : String) where
  front : Vive.Surface.Frontend
  resolved : source = .ok front
  input : Checked
  built : compiled = .ok input
  graph : Checked
  names : Selection.Names
  selected : input.prepareRoots target = .ok (graph,names)
  lexical : Lexical.ModuleCertificate front.checked graph root target

private def check (source : Result Vive.Surface.Frontend) (compiled : Result Checked) (root target : String) :
    Result (Certificate source compiled root target) := do
  match source, compiled with
  | .error why, _ | _, .error why => throw why
  | .ok front, .ok input =>
    match s : input.prepareRoots target with
    | .error why => throw why
    | .ok (graph,names) =>
      return ⟨front,rfl,input,rfl,graph,names,s,← Lexical.certifyFrontend front graph names root target⟩

abbrev Text (text root : String) (target := root) := Certificate (Lexical.resolveText text) (Vive.Compiler.fromSource text) root target

def certifyText (text root : String) (target := root) : Result (Text text root target) :=
  check (Lexical.resolveText text) (Vive.Compiler.fromSource text) root target

abbrev Files (files : Vive.Source.Files) (root : String) (target := root) :=
  Certificate (Lexical.resolveFiles files) (Vive.Compiler.fromFiles files) root target

def certifyFiles (files : Vive.Source.Files) (root : String) (target := root) : Result (Files files root target) :=
  check (Lexical.resolveFiles files) (Vive.Compiler.fromFiles files) root target

theorem interpreted_iff : Interpreted s n args v ↔ SourceReturns s n args v := by
  constructor
  · rintro ⟨prog,k,tr,r,ok⟩
    exact ⟨prog,r,Lexical.Program.execute_iff.mpr ⟨k,tr,ok⟩⟩
  · rintro ⟨prog,r,run⟩
    obtain ⟨k,tr,ok⟩ := Lexical.Program.execute_iff.mp run
    exact ⟨prog,k,tr,r,ok⟩

namespace Certificate
variable (cert : Certificate src compiled root target)

theorem original : Lexical.Program.resolved src = .ok (Lexical.Program.ofModule cert.front.checked) := by
  simp [Lexical.Program.resolved,cert.resolved,Except.map]

include cert in
theorem exec_iff : SourceReturns (Lexical.Program.resolved src) root args v ↔
    CompiledReturns compiled target args v policy mem := by
  let proof := cert.lexical.checked
  have source : SourceReturns (Lexical.Program.resolved src) root args v ↔
      (Lexical.Program.ofModule cert.front.checked).returns root args v := by simp [SourceReturns,cert.original]
  have targetRun : CompiledReturns compiled target args v policy mem ↔
      WorkerReturns cert.graph proof.entry.proc args v policy mem := by
    have selected := cert.lexical.checked.selected
    simp at selected
    simp [CompiledReturns,cert.built,cert.selected,selected,proof]
  have physical : proof.entry.proc.decl.args.length = proof.entry.profile.arity + 1 := proof.entry.valid.arity
  rw [source,targetRun,WorkerReturns,physical]
  constructor
  · intro run
    have count : args.length = proof.entry.profile.arity := (Lexical.Program.returns_iff proof.entry.body).mp run |>.1
    exact ⟨by rw [count],(proof.exec_iff count).mp run⟩
  · rintro ⟨h,r⟩
    exact (proof.exec_iff (by omega)).mpr r

include cert in
theorem execute_iff : Interpreted (Lexical.Program.resolved src) root args v ↔
    CompiledReturns compiled target args v policy mem :=
  interpreted_iff.trans cert.exec_iff

end Certificate

theorem text_iff (cert : Text text root target) :
    SourceReturns (Lexical.Program.fromText text) root args v ↔
      CompiledReturns (Vive.Compiler.fromSource text) target args v policy mem := cert.exec_iff

theorem files_iff (cert : Files files root target) :
    SourceReturns (Lexical.Program.fromFiles files) root args v ↔
      CompiledReturns (Vive.Compiler.fromFiles files) target args v policy mem := cert.exec_iff

end ViveProofs.Expressions.Document
