-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical
import Vive.Compiler.Correspondence.Lexical.Validator
import Vive.Compiler.Correspondence.Catalog

/-! Read a lexical program from retained source definitions. Discovering
    members uses the selected call targets as hints. Acceptance checks
    each body and closes all imports used by its derivation. The source
    relation depends solely on the catalog and its resolved names. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core (Checked CheckedProc Result)
open Core.Reference

private structure Original (catalog : Catalog) (key : String) where
  source : Expression.Source
  retained : catalog.retained key = .ok (.value source)
  proc : Procedure
  reading : Procedure.read source.types source.fn = .ok proc

private def original (catalog : Catalog) (key : String) : Result (Original catalog key) := do
  match h : catalog.retained key with
  | .error why => throw why
  | .ok (.framed _) => throw "expected a retained value procedure"
  | .ok (.value c) =>
    if c.adapter?.isSome then throw "generated adapter requires its own interpretation"
    match r : Procedure.read c.types c.fn with
    | .error why => throw why
    | .ok proc => return ⟨c,h,proc,r⟩

private def Original.definition (o : Original c k) : Definition := ⟨o.proc,(o.source.names[·]?)⟩

def Program.read (catalog : Catalog) : Program :=
  fun key => (original catalog key).toOption.map Original.definition

theorem Program.retained (read : Program.read catalog key = some d) :
    ∃ source, catalog.retained key = .ok (.value source) ∧ Procedure.read source.types source.fn = .ok d.body ∧
      d.resolve = (source.names[·]?) := by
  cases r : original catalog key <;> simp [Program.read,r,Except.toOption] at read
  rename_i src
  cases read
  exact ⟨src.source,src.retained,src.reading,rfl⟩

def physical (named : Selection.Names) (key : String) := (Selection.symbolOf named ⟨key,[]⟩).getD key

def family (catalog : Catalog) (graph : Checked) (named : Selection.Names) (members : List String) : Family :=
  ⟨Program.read catalog,graph,physical named,members⟩

private def verifier (catalog : Catalog) : Verifier (Program.read catalog) where
  read := fun key =>
    match h : original catalog key with
    | .error e => .error e
    | .ok o => .ok (⟨o.definition,by simp [Program.read,h,Except.toOption]⟩,hints o.source)
  calls := fun key =>
    match catalog.retained key with
    | .ok (.value c) => Verifier.targets c.fn (c.names[·]?)
    | _ => []
  size := catalog.bodies.size

abbrev ProgramCertificate (catalog : Catalog) (graph : Checked) (named : Selection.Names) (root : String) (form := Interface.scalar) :=
  Validation (Program.read catalog) graph (physical named) root root form

def certifyProgram (catalog : Catalog) (graph : Checked) (named : Selection.Names) (root : String) (form := Interface.scalar) :
    Result (ProgramCertificate catalog graph named root form) :=
  (verifier catalog).certify graph (physical named) root root form

/-- The source and native coverage rows use the same vector proof. -/
def packetCheck (catalog : Catalog) (graph : Checked) (named : Selection.Names) (root : String) :=
  Thunk.mk fun _ => certifyProgram catalog graph named root .vector

namespace ProgramCertificate

variable (cert : ProgramCertificate catalog graph named root form)

theorem retained :
    ∃ source, catalog.retained root = .ok (.value source) ∧
      Procedure.read source.types source.fn = .ok cert.entry.defn.body ∧
      cert.entry.defn.resolve = (source.names[·]?) := Program.retained cert.entry.body

/-- Every finite computation of the resolved program runs in the selected
    graph, under any provider, publishing the answer in its result places. -/
theorem produce (src : (Program.read catalog).produces root args value) :
    ∃ slots, Provider.Execution graph policy oracle (start cert.entry.proc args cert.entry.profile.result.width) [] mem host
      (.returned value.isSome slots) mem host ∧ published args.length cert.entry.profile.result value slots :=
  Validation.produce cert src

/-- Every completed execution recovers a source computation. -/
theorem observe (count : args.length = cert.entry.profile.arity)
    (run : Provider.Execution graph policy oracle (start cert.entry.proc args cert.entry.profile.result.width) [] mem host stop final last) :
    ∃ v slots, (Program.read catalog).produces root args v ∧ published args.length cert.entry.profile.result v slots ∧
      stop = .returned v.isSome slots ∧ final = mem ∧ last = host :=
  Validation.observe cert count run

/-- Exact agreement for all finite executions, including ordinary refusal. -/
theorem emits_iff (count : args.length = cert.entry.profile.arity) :
    (Program.read catalog).produces root args value ↔ ∃ fuel slots,
      Machine.exec graph policy fuel (start cert.entry.proc args cert.entry.profile.result.width) [] mem = .ok (.returned value.isSome slots,mem) ∧
      emitted args.length cert.entry.profile.result.width value slots :=
  Validation.emits_iff cert count

/-- The executable source interpreter produces an answer at some
    sufficient budget exactly when the compiled worker returns it. -/
theorem evaluate_iff (count : args.length = cert.entry.profile.arity) :
    (∃ fuel trace, (Program.read catalog).evaluate fuel (some root) args = some (trace,value)) ↔ ∃ fuel slots,
      Machine.exec graph policy fuel (start cert.entry.proc args cert.entry.profile.result.width) [] mem = .ok (.returned value.isSome slots,mem) ∧
      emitted args.length cert.entry.profile.result.width value slots :=
  Validation.evaluate_iff cert count

variable (cert : ProgramCertificate catalog graph named root)

theorem forward (src : (Program.read catalog).returns root args value) :
    ∃ slots, Provider.Execution graph policy oracle (start cert.entry.proc args) [] mem host
      (.returned value.isSome slots) mem host ∧ produced args.length cert.entry.profile.result value slots :=
  Validation.forward cert src

theorem backward (count : args.length = cert.entry.profile.arity)
    (run : Provider.Execution graph policy oracle (start cert.entry.proc args) [] mem host stop final last) :
    ∃ v slots, (Program.read catalog).returns root args v ∧ produced args.length cert.entry.profile.result v slots ∧
      stop = .returned v.isSome slots ∧ final = mem ∧ last = host :=
  Validation.backward cert count run

theorem exec_iff (count : args.length = cert.entry.profile.arity) :
    (Program.read catalog).returns root args value ↔ ∃ fuel slots,
      Machine.exec graph policy fuel (start cert.entry.proc args) [] mem = .ok (.returned value.isSome slots,mem) ∧
      slots[args.length]? = some (value.map Value.word) :=
  Validation.exec_iff cert count

theorem execute_iff (count : args.length = cert.entry.profile.arity) :
    (∃ fuel trace, (Program.read catalog).execute fuel (some root) args = some (trace,value)) ↔ ∃ fuel slots,
      Machine.exec graph policy fuel (start cert.entry.proc args) [] mem = .ok (.returned value.isSome slots,mem) ∧
      slots[args.length]? = some (value.map Value.word) :=
  Validation.execute_iff cert count

end ProgramCertificate

end Vive.Compiler.Correspondence.Lexical
