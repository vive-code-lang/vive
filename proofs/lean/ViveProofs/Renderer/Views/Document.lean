-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.ABI.Profile
import ViveProofs.Renderer.Views.Group.Sections
import ViveProofs.Expressions.Clients

/-! # Authored byte programs through public C calls

    `certifyFiles` resolves a captured source tree, selects its public
    root, and reads the actual C export of the compiled files.
    `files_iff` relates terminating calls to the lexical evaluator,
    including the worker's final memory and all result words. It
    covers aliasing read-only ranges and disjoint mutable ranges,
    including nested windows and edits before refusal. The premises
    describe admitted hosts with live view backing and result objects.
    `client_iff` uses separate captures of a client and its provider.
    `Call.locality` replays the same reply and view edits for other
    admitted heaps that agree on the readable input bytes.
    `Call.continues_iff` relates absence of a finite lexical result
    to a C call that continues at every budget. -/
namespace ViveProofs.Renderer.Views.Document
open Vive
open Vive.Core hiding Program
open Reference
open Compiler.Correspondence.Lexical.Borrowed (Program)
open Compiler.Rendered (Request)
open Expressions.Views (Evaluated)
open ABI (Caller Supplied)
open C.Views (Heap)

structure Call (meaning : α → Program) (source : Result α) (compiled : Result Checked) (root target : String)
    (req : Request) (profile : Option Bool := none) where
  doc : Expressions.Views.Translation meaning source compiled root target
  code : Artifact req doc.graph target doc.input profile

variable {α : Type} {meaning : α → Program} {src : Result α}

def certify (doc : Expressions.Views.Translation meaning src compiled root target) (req : Request)
    (profile : Option Bool := none) :
    Result (Call meaning src compiled root target req profile) := do
  return ⟨doc,← Views.inspect req doc.graph target doc.input profile⟩

abbrev Text (text root : String) (req : Request) (target := root) (profile : Option Bool := none) :=
  Call (fun f => Program.ofModule f.checked) (Compiler.Correspondence.Lexical.resolveText text) (Compiler.fromSource text) root target req profile

def certifyText (text root : String) (req : Request) (target := root)
    (profile : Option Bool := none) : Result (Text text root req target profile) := do
  certify (← Expressions.Views.certifyText text root target) req profile

abbrev Files (files : Source.Files) (root : String) (req : Request) (target := root) (profile : Option Bool := none) :=
  Call (fun f => Program.ofModule f.checked) (Compiler.Correspondence.Lexical.resolveFiles files) (Compiler.fromFiles files) root target req profile

def certifyFiles (files : Source.Files) (root : String) (req : Request) (target := root)
    (profile : Option Bool := none) : Result (Files files root req target profile) := do
  certify (← Expressions.Views.certifyFiles files root target) req profile

abbrev Client (s : ViveProofs.Supplied.Snapshot) (root : String) (req : Request) (target := root) (profile : Option Bool := none) :=
  Call Expressions.Clients.Sources.meaning (Expressions.Clients.sources s) (Expressions.Clients.compiled s) root target req profile

def certifyClient (s : ViveProofs.Supplied.Snapshot) (root : String) (req : Request) (target := root)
    (profile : Option Bool := none) : Result (Client s root req target profile) := do
  certify (← Expressions.Clients.certify s root target) req profile

namespace Call
variable (c : Call meaning src compiled root target req profile)

abbrev wrapper := c.code.header.wrapper

theorem issuedWith : Compiler.Rendered.Views.Profile.output profile (compiled.bind (req.emit · target)) = .ok c.code.product ∧ c.wrapper.name = req.symbol ∧
    Exports.Occurs c.code.header.text c.code.product.code ∧
    ∀ f ∈ c.code.image.all, Exports.Occurs f.definition.text c.code.product.code := by
  refine ⟨?_,c.code.header.named,Exports.inUnit _ (Vive.C.Views.Public.member c.code.header.last),?_⟩
  · simp only [c.doc.built,Except.bind]; exact c.code.generated
  · exact fun f _ => Group.inUnit _ f.definition.member

theorem issued (c : Call meaning src compiled root target req) : compiled.bind (req.emit · target) = .ok c.code.product ∧ c.wrapper.name = req.symbol ∧
    Exports.Occurs c.code.header.text c.code.product.code ∧
    ∀ f ∈ c.code.image.all, Exports.Occurs f.definition.text c.code.product.code :=
  c.issuedWith

private theorem evaluated :
    Evaluated (src.map meaning) root xs policy m v final ↔
      ((meaning c.doc.front).serial policy).produces root xs m v final := by
  simpa [Evaluated,c.doc.original] using
    (Program.evaluate_iff (p := (meaning c.doc.front).serial policy) (name := root) (xs := xs) (m := m) (v := v) (state := final)).symm

variable (rt : C.Views.Runtime.Checked clang header) (macros : C.Scalar.Helpers)
variable {h : Caller} {m : Memory} {policy : RunPolicy} (ok : ABI.Supplied c.wrapper h m)
include rt ok

theorem source_iff (policy : RunPolicy) :
    (∃ fuel, ABI.run c.code.product clang header macros fuel h m.regions = .returned reply heap) ↔
      ∃ v final, Evaluated (src.map meaning) root (arguments h) policy m v final ∧
        Delivery c.wrapper h m final v reply heap := by
  simp only [evaluated c]
  exact lexical_iff c.code c.doc.lexical ok rt macros policy

theorem returns (seen : Evaluated (src.map meaning) root (arguments h) policy m v final) :
    ∃ fuel reply heap, ABI.run c.code.product clang header macros fuel h m.regions = .returned reply heap ∧
      Delivery c.wrapper h m final v reply heap :=
  lexical_return c.code c.doc.lexical ok rt macros ((evaluated c).mp seen)

theorem continues_iff (policy : RunPolicy) :
    (∀ v final, ¬ Evaluated (src.map meaning) root (arguments h) policy m v final) ↔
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

/-- Bytes outside the source read footprint cannot affect the
    public reply or the edits to the source memory. The new heap
    must back the caller's arguments and result objects. -/
theorem locality (policy : RunPolicy)
    (done : ABI.run c.code.product clang header macros fuel h m.regions = .returned reply heap) :
    ∃ v final, Delivery c.wrapper h m final v reply heap ∧
      Compiler.Correspondence.Lexical.Borrowed.Writes.Replays
        (c.doc.lexical.reads (arguments h)) (c.doc.lexical.writes (arguments h))
        (fun mem after_ => Supplied c.wrapper h mem → ∃ n out,
          ABI.run c.code.product clang header macros n h mem.regions = .returned reply out ∧
            Delivery c.wrapper h mem after_ v reply out) m final := by
  obtain ⟨v,final,seen,delivery⟩ := (c.source_iff rt macros ok policy).mp ⟨fuel,done⟩
  have run := c.doc.evaluate_iff.mp seen
  refine ⟨v,final,delivery,(c.doc.locality run).map ?_⟩
  intro mem next replay valid
  obtain ⟨n,_,out,ran,d⟩ := c.returns rt macros valid (c.doc.evaluate_iff.mpr replay)
  rw [delivery.status d]
  exact ⟨n,out,ran,d⟩

omit rt ok in
theorem configured_iff (c : Call meaning src compiled root target req (some fast))
    (rt : C.Views.Runtime.Checked env.clang header) (active : C.Views.Runtime.Active env h.bigEndian header)
    (matches_ : C.Preprocessor.Speed.enabled active.source.macros = fast)
    (output : compiled.bind (req.emit · target) = .ok raw)
    (macros : C.Scalar.Helpers) (ok : ABI.Supplied c.wrapper h m) (policy : RunPolicy) :
    (∃ fuel, ABI.configured raw env header macros fuel h m.regions = .returned reply heap) ↔
      ∃ v final, Evaluated (src.map meaning) root (arguments h) policy m v final ∧
        Delivery c.wrapper h m final v reply heap := by
  simp only [c.doc.built,Except.bind] at output
  simp only [ABI.configured_eq active matches_ output c.code.toEmission,ABI.linked_eq active]
  exact c.source_iff rt macros ok policy

end Call

theorem files_iff (c : Files files root req target profile) (rt : C.Views.Runtime.Checked clang header)
    (macros : C.Scalar.Helpers) (ok : Supplied c.wrapper h m) (policy : RunPolicy) :
    (∃ fuel, ABI.run c.code.product clang header macros fuel h m.regions = .returned reply heap) ↔
      ∃ v final, Evaluated (Program.fromFiles files) root (arguments h) policy m v final ∧
        Delivery c.wrapper h m final v reply heap :=
  c.source_iff rt macros ok policy

theorem client_iff (c : Client snap root req target profile) (rt : C.Views.Runtime.Checked clang header)
    (macros : C.Scalar.Helpers) (ok : Supplied c.wrapper h m) (policy : RunPolicy) :
    (∃ fuel, ABI.run c.code.product clang header macros fuel h m.regions = .returned reply heap) ↔
      ∃ v final, Evaluated (Expressions.Clients.program snap) root (arguments h) policy m v final ∧
        Delivery c.wrapper h m final v reply heap :=
  c.source_iff rt macros ok policy

end ViveProofs.Renderer.Views.Document
