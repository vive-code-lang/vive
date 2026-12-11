-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Tuple.Lexical
import ViveProofs.ABI.Inputs
import ViveProofs.Exports.Source
import ViveProofs.Exports.Emission
import ViveProofs.Expressions.Document

/-!
# From authored copyable values to public C results

Resolve the original file snapshot, select its compiled worker and
read the public function actually issued by the native exporter. The
lexical interpreter and this C call agree on ordinary refusal or the
complete packet, including the caller's result objects.
-/
namespace ViveProofs.ABI.Document
open Vive.Core Vive.Compiler.Correspondence
open Vive.Compiler.ValueABI (Signature signature)
open Vive.Compiler.ValueABI.Rendered (readExport)
open Vive.Compiler.Rendered (Request)
open Expressions.Document (SourceProduces Evaluated CompiledEmits)

structure Call (source : Result Vive.Surface.Frontend) (compiled : Result Checked)
    (root target : String) (req : Request) where
  doc : Expressions.Document.Certificate source compiled root target .vector
  layout : Signature doc.front.checked.types doc.lexical.fn
  declared : signature doc.front.checked.types doc.lexical.fn = .ok layout
  code : Vive.Compiler.ValueABI.Rendered.Export layout doc.input doc.graph target req

def certify (doc : Expressions.Document.Certificate src compiled root target .vector) (req : Request) :
    Result (Call src compiled root target req) := do
  let ⟨layout,declared⟩ ← Result.attach (signature doc.front.checked.types doc.lexical.fn)
  let code ← readExport layout doc.input doc.graph target req
  return ⟨doc,layout,declared,code⟩

abbrev Text (text root : String) (req : Request) (target := root) :=
  Call (Lexical.resolveText text) (Vive.Compiler.fromSource text) root target req

def certifyText (text root : String) (req : Request) (target := root) : Result (Text text root req target) := do
  certify (← Expressions.Document.certifyText text root target .vector) req

abbrev Files (files : Vive.Source.Files) (root : String) (req : Request) (target := root) :=
  Call (Lexical.resolveFiles files) (Vive.Compiler.fromFiles files) root target req

def certifyFiles (files : Vive.Source.Files) (root : String) (req : Request) (target := root) :
    Result (Files files root req target) := do
  certify (← Expressions.Document.certifyFiles files root target .vector) req

namespace Call
variable (c : Call src compiled root target req)

/-- Both parsed definitions occur in the code returned by the
exporter under the requested public symbol. -/
theorem issued : compiled.bind (req.emit · target) = .ok c.code.call.product ∧
    c.code.call.public_.adapter.name = req.symbol ∧
    Exports.Occurs c.code.call.text c.code.call.product.code ∧
    Exports.Occurs c.code.call.body.image.definition.text c.code.call.product.code := by
  have sent := c.code.call.emitted
  obtain ⟨_,_,_,_,from_⟩ := Exports.emission sent
  refine ⟨?_,c.code.call.public_.shape.named.trans from_.symbol,?_,?_⟩
  · simp only [c.doc.built,Except.bind]; exact sent
  · exact Exports.inUnit _ (List.mem_of_getLast? c.code.call.last)
  · exact Exports.inUnit _ c.code.call.body.image.definition.member

variable {args : List UInt64} (arity : args.length = c.layout.inputs.width)
  (ranges : Tuple.DestinationsOK c.code.call.public_.adapter dst)
  (objects : Tuple.Objects c.code.call.public_.adapter dst caller)
include arity ranges objects

theorem produces_iff : SourceProduces (Lexical.Program.resolved src) root args value ↔
    Tuple.Returned c.code args dst caller value := by
  simp only [SourceProduces,c.doc.original,Except.ok.injEq,exists_eq_left']
  exact Tuple.lexical_iff c.code c.doc.lexical.checked arity ranges objects

theorem compiled_iff : CompiledEmits compiled target args value policy mem ↔ Tuple.Returned c.code args dst caller value :=
  c.doc.emits_iff.symm.trans (c.produces_iff arity ranges objects)

theorem evaluated_iff : Evaluated (Lexical.Program.resolved src) root args value ↔ Tuple.Returned c.code args dst caller value :=
  Expressions.Document.evaluated_iff.trans (c.produces_iff arity ranges objects)

theorem continues_iff : (∀ value, ¬Evaluated (Lexical.Program.resolved src) root args value) ↔
    ∀ fuel, ∃ st, Tuple.run c.code.call (Vive.Compiler.ValueABI.words args) dst caller fuel = .running st := by
  simp only [Expressions.Document.evaluated_iff,SourceProduces,c.doc.original,Except.ok.injEq,exists_eq_left']
  exact Tuple.continues_iff c.code c.doc.lexical.checked arity ranges objects

end Call

theorem text_iff (c : Text text root req target) (arity : args.length = c.layout.inputs.width)
    (ranges : Tuple.DestinationsOK c.code.call.public_.adapter dst)
    (objects : Tuple.Objects c.code.call.public_.adapter dst caller) :
    Evaluated (Lexical.Program.fromText text) root args value ↔ Tuple.Returned c.code args dst caller value :=
  c.evaluated_iff arity ranges objects

theorem files_iff (c : Files files root req target) (arity : args.length = c.layout.inputs.width)
    (ranges : Tuple.DestinationsOK c.code.call.public_.adapter dst)
    (objects : Tuple.Objects c.code.call.public_.adapter dst caller) :
    Evaluated (Lexical.Program.fromFiles files) root args value ↔ Tuple.Returned c.code args dst caller value :=
  c.evaluated_iff arity ranges objects

end ViveProofs.ABI.Document
