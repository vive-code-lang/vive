-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.ABI.Linked
import ViveProofs.Renderer.Views.Document.Lexical

/-! # Target-dependent public C calls

    The issued C unit is the input to configured execution. The
    active header supplies both the optimization macros and the
    packed-byte macros. The profile certificate reads every worker
    from the resulting definition texts, including guarded copies.
    Projection.visible gives equality of the fully visible source
    lines after partial evaluation of the speed predicates. -/
namespace ViveProofs.Renderer.Views.ABI
open Vive Vive.Core Reference
open Renderer.Optimization (Completed)
open C.Views (Heap Admitted)
open C.Views.Runtime (Active Environment)

def configured (product : C.Export) (env : Environment) (header : String) (macros : C.Scalar.Helpers)
    (fuel : Nat) (h : Caller) (heap : Heap) : Result :=
  let selected := (env.select header).bind fun src => Compiler.Rendered.Views.Profile.active env.settings src.macros product
  match selected with
  | some item => linked item env header macros fuel h heap
  | none => .undefined

variable {req : Compiler.Rendered.Request} {source origin : Checked} {root header : String} {env : Environment}
variable {h : Caller} {m : Memory} {reply : Reply} {heap : Heap} {raw : C.Export} {fast : Bool}
variable (contents : Active env h.bigEndian header) (profile : C.Preprocessor.Speed.enabled contents.source.macros = fast)
variable (issued : req.emit origin root = .ok raw)

include contents profile issued in
theorem configured_eq (e : Emission req source root origin (some fast)) (macros fuel data) :
    configured raw env header macros fuel h data = linked e.product env header macros fuel h data := by
  obtain ⟨_,made,found⟩ := Compiler.Rendered.Views.Profile.origin e.generated
  cases Except.ok.inj (made.symm.trans issued)
  rw [configured,contents.selected,Option.some_bind,Compiler.Rendered.Views.Profile.linked,profile,found]

variable (rt : C.Views.Runtime.Checked env.clang header) (macros : C.Scalar.Helpers)
include contents profile issued rt

theorem configured_rejected (e : Emission req source root origin (some fast)) (bad : ¬Admitted h.addresses e.header.wrapper.regions) :
    configured raw env header macros fuel h heap = .returned (decline e.header.wrapper) heap := by
  rw [configured_eq contents profile issued e,linked_eq contents]
  exact rejected rt macros e bad

variable (a : Artifact req source root origin (some fast)) (ok : Supplied a.header.wrapper h m)
include ok

theorem configured_defined (fuel : Nat) : configured raw env header macros fuel h m.regions ≠ .undefined := by
  rw [configured_eq contents profile issued a.toEmission,linked_eq contents]
  exact defined a rt macros ok fuel

theorem configured_source_iff (policy : RunPolicy) :
    (∃ fuel, configured raw env header macros fuel h m.regions = .returned reply heap) ↔
    ∃ seen final_, Completed source a.original policy (h.logical a.header.wrapper.outputs.length) m seen final_ ∧
      Effect a.header.wrapper h m seen final_ reply heap := by
  simp only [configured_eq contents profile issued a.toEmission]
  exact linked_source_iff a rt contents macros ok policy

theorem configured_lexical_iff (l : Compiler.Correspondence.Lexical.Borrowed.Certificate program source name root) (policy : RunPolicy) :
    (∃ fuel, configured raw env header macros fuel h m.regions = .returned reply heap) ↔
      ∃ value final_, (program.serial policy).produces name (Document.arguments h) m value final_ ∧
        Document.Delivery a.header.wrapper h m final_ value reply heap := by
  simp only [configured_eq contents profile issued a.toEmission,linked_eq contents]
  exact Document.lexical_iff a l ok rt macros policy
end ViveProofs.Renderer.Views.ABI
