-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Lexical
import ViveProofs.Expressions.Document

/-! Interpret the resolved declarations before planning the physical layout.
    Compare this program to the public C function issued by compiling the
    same text or captured files. -/
namespace ViveProofs.Exports.Document
open Vive.Core
open Vive.Compiler.Correspondence Vive.C.Scalar
open Expressions.Document (SourceReturns Interpreted)

structure Call (source : Result Vive.Surface.Frontend) (compiled : Result Checked)
    (root target : String) (req : Request) where
  doc : Expressions.Document.Certificate source compiled root target
  function : WordCall doc.graph target (req.emit doc.input target)

def certify (doc : Expressions.Document.Certificate src compiled root target) (req : Request) :
    Result (Call src compiled root target req) := do
  let artifact : Artifact _ _ _ ← Vive.Compiler.Rendered.readExport doc.input doc.graph target req
  return ⟨doc, ← artifact.wordCall⟩

abbrev Text (text root : String) (req : Request) (target := root) :=
  Call (Lexical.resolveText text) (Vive.Compiler.fromSource text) root target req

def certifyText (text root : String) (req : Request) (target := root) : Result (Text text root req target) := do
  certify (← Expressions.Document.certifyText text root target) req

abbrev Files (files : Vive.Source.Files) (root : String) (req : Request) (target := root) :=
  Call (Lexical.resolveFiles files) (Vive.Compiler.fromFiles files) root target req

def certifyFiles (files : Vive.Source.Files) (root : String) (req : Request) (target := root) :
    Result (Files files root req target) := do
  certify (← Expressions.Document.certifyFiles files root target) req

/-- Observable public call of the two inspected definitions. -/
def Returned (c : Artifact graph root action) (args : List UInt64) (dst : Nat)
    (initial : Store) (value : Option UInt64) : Prop :=
  ∃ fuel final, c.run (scalarInputs args) dst initial fuel = .returned value.isSome final ∧
    hostResult dst value.isSome final = value

namespace Call
variable (c : Call src compiled root target req)

def code := c.function.code

/-- Compiling the original input and invoking the exporter issues this
    product, whose text contains both inspected definitions. -/
theorem issued : (compiled.bind (req.emit · target)) = .ok c.code.product ∧
    c.code.call.adapter.name = req.symbol ∧ Occurs c.code.call.text c.code.product.code ∧
    Occurs c.code.call.image.definition.text c.code.product.code := by
  have emitted := c.code.emitted
  obtain ⟨_,_,_,_,sent⟩ := emission emitted
  refine ⟨?_, c.code.call.named.trans sent.symbol, c.code.code⟩
  simp only [c.doc.built,Except.bind]
  exact emitted

theorem returns_iff (args : List UInt64) (count : args.length = c.doc.lexical.fn.params.size)
    (out : Writable c.code.call.adapter.result dst initial) :
    SourceReturns (Lexical.Program.resolved src) root args value ↔ Returned c.code args dst initial value := by
  simp only [SourceReturns,c.doc.original,Except.ok.injEq,exists_eq_left']
  exact c.function.returns_iff c.doc.lexical.checked args (count.trans c.doc.lexical.arity.symm) out

/-- The lexical interpreter and the C call each get their own budget. -/
theorem execute_iff (args : List UInt64) (count : args.length = c.doc.lexical.fn.params.size)
    (out : Writable c.code.call.adapter.result dst initial) :
    Interpreted (Lexical.Program.resolved src) root args value ↔ Returned c.code args dst initial value :=
  Expressions.Document.interpreted_iff.trans (c.returns_iff args count out)

theorem continues_iff (args : List UInt64) (count : args.length = c.doc.lexical.fn.params.size)
    (out : Writable c.code.call.adapter.result dst initial) :
    (∀ value, ¬ Interpreted (Lexical.Program.resolved src) root args value) ↔
      ∀ fuel, ∃ st, c.code.run (scalarInputs args) dst initial fuel = .running st := by
  simp only [Expressions.Document.interpreted_iff,SourceReturns,c.doc.original,Except.ok.injEq,exists_eq_left']
  exact c.function.continues_iff c.doc.lexical.checked args (count.trans c.doc.lexical.arity.symm) out

end Call

theorem text_iff (c : Text text root req target) (args : List UInt64) (count : args.length = c.doc.lexical.fn.params.size)
    (out : Writable c.code.call.adapter.result dst initial) :
    Interpreted (Lexical.Program.fromText text) root args value ↔ Returned c.code args dst initial value :=
  c.execute_iff args count out

theorem files_iff (c : Files files root req target) (args : List UInt64) (count : args.length = c.doc.lexical.fn.params.size)
    (out : Writable c.code.call.adapter.result dst initial) :
    Interpreted (Lexical.Program.fromFiles files) root args value ↔ Returned c.code args dst initial value :=
  c.execute_iff args count out

end ViveProofs.Exports.Document
