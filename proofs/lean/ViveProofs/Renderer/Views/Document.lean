-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Document.Lexical
import ViveProofs.Exports.Source

/-! # Authored byte programs through public C calls

    `certifyFiles` resolves a captured source tree, selects its public
    root, and reads the actual C export of the compiled files.
    `files_iff` relates terminating calls to the lexical evaluator,
    including the worker's final memory and all result words. It
    covers aliasing read-only ranges and disjoint mutable ranges,
    including nested windows and edits before refusal. The premises
    describe admitted hosts with live view backing and result objects.
    `Call.continues_iff` relates absence of a finite lexical result
    to a C call that continues at every budget. -/
namespace ViveProofs.Renderer.Views.Document
open Vive Vive.Core Reference
open Compiler.Correspondence.Lexical.Borrowed (Program)
open Compiler.Rendered (Request)
open Expressions.Views (Evaluated)
open ABI (Caller Supplied)
open C.Views (Heap)

structure Call (source : Result Surface.Frontend) (compiled : Result Checked) (root target : String) (req : Request) where
  doc : Expressions.Views.Certificate source compiled root target
  code : Artifact req doc.graph target doc.input

def certify (doc : Expressions.Views.Certificate src compiled root target) (req : Request) :
    Result (Call src compiled root target req) := do
  return ⟨doc,← Views.inspect req doc.graph target doc.input⟩

abbrev Text (text root : String) (req : Request) (target := root) :=
  Call (Compiler.Correspondence.Lexical.resolveText text) (Compiler.fromSource text) root target req

def certifyText (text root : String) (req : Request) (target := root) : Result (Text text root req target) := do
  certify (← Expressions.Views.certifyText text root target) req

abbrev Files (files : Source.Files) (root : String) (req : Request) (target := root) :=
  Call (Compiler.Correspondence.Lexical.resolveFiles files) (Compiler.fromFiles files) root target req

def certifyFiles (files : Source.Files) (root : String) (req : Request) (target := root) : Result (Files files root req target) := do
  certify (← Expressions.Views.certifyFiles files root target) req

namespace Call
variable (c : Call src compiled root target req)

abbrev wrapper := c.code.header.wrapper

theorem issued : compiled.bind (req.emit · target) = .ok c.code.product ∧ c.wrapper.name = req.symbol ∧
    Exports.Occurs c.code.header.text c.code.product.code ∧
    ∀ f ∈ c.code.image.all, Exports.Occurs f.definition.text c.code.product.code := by
  refine ⟨?_,c.code.header.named,Exports.inUnit _ (List.mem_of_getLast? c.code.header.last),?_⟩
  · simp only [c.doc.built,Except.bind]; exact c.code.generated
  · exact fun f _ => Exports.inUnit _ f.definition.member

private theorem evaluated :
    Evaluated (Program.resolved src) root xs policy m v final ↔
      ((Program.ofModule c.doc.front.checked).serial policy).produces root xs m v final := by
  constructor
  · rintro ⟨_,fuel,trace,found,run⟩
    cases Except.ok.inj (found.symm.trans c.doc.original)
    exact Program.evaluate_iff.mpr ⟨fuel,trace,run⟩
  · intro produced
    obtain ⟨fuel,trace,run⟩ := Program.evaluate_iff.mp produced
    exact ⟨_,fuel,trace,c.doc.original,run⟩

variable (rt : C.Views.Runtime.Checked clang header) (macros : C.Scalar.Helpers)
variable {h : Caller} {m : Memory} {policy : RunPolicy} (ok : ABI.Supplied c.wrapper h m)
include rt ok

theorem source_iff (policy : RunPolicy) :
    (∃ fuel, ABI.run c.code.product clang header macros fuel h m.regions = .returned reply heap) ↔
      ∃ v final, Evaluated (Program.resolved src) root (arguments h) policy m v final ∧
        Delivery c.wrapper h m final v reply heap := by
  simp only [evaluated c]
  exact lexical_iff c.code c.doc.lexical ok rt macros policy

theorem returns (seen : Evaluated (Program.resolved src) root (arguments h) policy m v final) :
    ∃ fuel reply heap, ABI.run c.code.product clang header macros fuel h m.regions = .returned reply heap ∧
      Delivery c.wrapper h m final v reply heap :=
  lexical_return c.code c.doc.lexical ok rt macros ((evaluated c).mp seen)

theorem continues_iff (policy : RunPolicy) :
    (∀ v final, ¬ Evaluated (Program.resolved src) root (arguments h) policy m v final) ↔
      ∀ fuel, ABI.run c.code.product clang header macros fuel h m.regions = .running := by
  constructor
  · intro absent fuel
    cases ran : ABI.run c.code.product clang header macros fuel h m.regions with
    | undefined => exact (ABI.defined c.code rt macros ok fuel ran).elim
    | running => rfl
    | returned reply heap =>
      obtain ⟨v,final,seen,_⟩ := (c.source_iff rt macros ok policy).mp ⟨fuel,ran⟩
      exact (absent v final seen).elim
  · intro pending v final seen
    obtain ⟨fuel,_,_,done,_⟩ := c.returns rt macros ok seen
    cases done.symm.trans (pending fuel)

end Call

theorem files_iff (c : Files files root req target) (rt : C.Views.Runtime.Checked clang header)
    (macros : C.Scalar.Helpers) (ok : Supplied c.wrapper h m) (policy : RunPolicy) :
    (∃ fuel, ABI.run c.code.product clang header macros fuel h m.regions = .returned reply heap) ↔
      ∃ v final, Evaluated (Program.fromFiles files) root (arguments h) policy m v final ∧
        Delivery c.wrapper h m final v reply heap :=
  c.source_iff rt macros ok policy

end ViveProofs.Renderer.Views.Document
