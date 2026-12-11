-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Clients
import ViveProofs.Expressions.Packages.Execution
import Vive.Compiler.Correspondence.Sources.Packages
import Vive.Compiler.Package.Admission

/-! A package exposes source parameters with a nominal entry contract.
    Its declared exits may carry the result through distinct sets of
    physical places. Evaluate the retained values and reconstruct their
    logical answers from the selected execution of the linked package. -/
namespace ViveProofs.Expressions.Packages
open Vive.Core Reference Vive.Compiler Vive.Compiler.Correspondence
open Lexical (Packet)
open Lexical.Borrowed (Actuals)

abbrev Units := List Package.Unit
abbrev Sources := List Package.Admitted

def program (units : Units) (sources : Sources) (input : Checked) :=
  Lexical.Borrowed.Program.client (packageCatalog sources input units) input

def encoding (units : Units) (sources : Sources) (input : Checked) (name : String) :=
  (Lexical.Borrowed.plans (packageCatalog sources input units) name).encoding

def accepts (units : Units) (sources : Sources) (name : String) (args : Actuals) :=
  ∃ input d, Package.link units = .ok input ∧ (program units sources input) name = some d ∧ d.decl.accepts args

def evaluated (units : Units) (sources : Sources) (name : String) (args : Actuals) (policy : RunPolicy)
    (mem : Memory) (v : Option Packet) (final : Memory) :=
  ∃ input k log, Package.link units = .ok input ∧
    ((program units sources input).serial policy).evaluate k name args mem = some (log,v,final)

def emitted (units : Units) (sources : Sources) (name : String) (args : Actuals) (policy : RunPolicy)
    (mem : Memory) (v : Option Packet) (final : Memory) :=
  ∃ input graph names q, Package.link units = .ok input ∧ input.prepareRoots name = .ok (graph,names) ∧
    graph.findProc? name = some q ∧ Lexical.Borrowed.emits graph q policy args mem v final (encoding units sources input name)

structure Translation (meaning : Checked → Lexical.Borrowed.Program) (format : Checked → Lexical.Encoding)
    (compiled : Result Checked) (name : String) where
  input : Checked
  linked : compiled = .ok input
  graph : Checked
  names : Selection.Names
  selected : input.prepareRoots name = .ok (graph,names)
  lexical : Lexical.Borrowed.Certificate (meaning input) graph name name [] false true (format input)

private def check {meaning : Checked → Lexical.Borrowed.Program} {format : Checked → Lexical.Encoding} (compiled : Result Checked) (name : String)
    (verify : ∀ input graph (_names : Selection.Names),
      Result (Lexical.Borrowed.Certificate (meaning input) graph name name [] false true (format input))) :
    Result (Translation meaning format compiled name) := do
  match compiled with
  | .error why => throw why
  | .ok input =>
    match selected : input.prepareRoots name with
    | .error why => throw why
    | .ok (graph,names) =>
      return ⟨input,rfl,graph,names,selected,← verify input graph names⟩

abbrev Certificate (units : Units) (sources : Sources) (name : String) :=
  Translation (program units sources) (fun p => encoding units sources p name) (Package.link units) name

def certify (units : Units) (sources : Sources) (name : String) : Result (Certificate units sources name) :=
  check (Package.link units) name fun input graph names =>
    Lexical.Borrowed.certifyClient (packageCatalog sources input units) input graph names name
      (nominal := true) (encoding := encoding units sources input name)

theorem source_iff (c : Certificate units sources name) (valid : accepts units sources name args) :
    evaluated units sources name args policy m value final ↔ emitted units sources name args policy m value final := by
  have root := c.lexical.selected
  simp at root
  have domain : c.lexical.entry.defn.decl.accepts args := by
    have body : (program units sources c.input) name = some c.lexical.entry.defn := c.lexical.entry.body
    simpa [accepts,c.linked,body] using valid
  simpa [evaluated,emitted,c.linked,c.selected,root,Lexical.Borrowed.Program.evaluate_iff] using
    c.lexical.projected_iff (policy := policy) (m := m) (val := value) (s := final) domain

end ViveProofs.Expressions.Packages
