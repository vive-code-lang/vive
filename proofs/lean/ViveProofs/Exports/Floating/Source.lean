-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Results
import ViveProofs.Exports.Source

/-!
# Complete source-to-public execution of a mixed scalar entry

`certifyFile` starts from captured Vive source and the caller's
ordinary export request. Its proof includes the actual output,
all parsed C definitions, their symbol bindings, and the selected
graph's relation to the expanded source. On the reference platform
`source_iff` equates the possible C return and caller store with
the corresponding completed source interpretation. The theorem
works through an optimized graph with a separate fuel budget.

`permitted_result` on the file's artifact additionally covers
permitted host results under the corresponding platform contract.
The entry's optional control test is explicit in both cases.
-/

namespace ViveProofs.Exports.Floating

open Vive.Core Reference
open Vive.Compiler.RenderedFloating.Export (readExport)
open Renderer.Floating (canonical)

structure File (files : Vive.Source.Files) (root : String) (request : Request) where
  translation : Surface.Translation files root
  artifact : Artifact translation.selected.graph root (request.emit translation.input root)

def certifyFile (files : Vive.Source.Files) (root : String) (request : Request) : Result (File files root request) := do
  let tr ← Surface.certify files root
  return ⟨tr, ← readExport tr.input tr.selected.graph root request⟩

variable (c : File files root req)

theorem issued_member (a : Artifact source root output) (f : Native.FloatingC.Group.Member a.target a.product.unit) :
    Occurs f.view.definition.text a.product.code := by
  have eq := Except.ok.inj f.view.rendered
  exact inUnit _ (Eq.mpr (congrArg (fun u => f.view.definition.text ∈ u.definitions) eq) f.view.definition.member)

theorem worker_member (a : Artifact source root output) :
    a.call.image.definition.text ∈ a.product.unit.definitions := by
  have eq := Except.ok.inj a.call.image.root.view.rendered
  have hit := a.call.image.definition.member
  exact Eq.mpr (congrArg (fun u => a.call.image.definition.text ∈ u.definitions) eq) hit

theorem definitions : Occurs c.artifact.call.text c.artifact.product.code ∧
    Occurs c.artifact.call.image.definition.text c.artifact.product.code ∧
    c.artifact.call.adapter.call.name = req.symbol ∧ Authorized c.translation.selected.graph req.options.trusted := by
  obtain ⟨_, trace⟩ := Exports.selected (s := c.translation.selected) c.artifact.emitted
  exact ⟨inUnit _ c.artifact.call.member, inUnit _ (worker_member _), c.artifact.call.named.trans trace.symbol, trace.allowed⟩

def Meaning (policy : RunPolicy) (mem : Memory) (xs : List Datum) (value : Option Datum) :=
  ∃ out, Specification.Completed c.translation.selected.whole.meaning root policy Provider.closed (slots xs) mem ()
    (some (value.isSome, out)) mem () ∧ Staged c.artifact.call.arity out value.isSome value

theorem selected_iff : Meaning c policy mem xs val ↔
    Finished c.translation.selected.graph c.artifact.original policy mem c.artifact.call.arity xs val := by
  simp only [Meaning, Specification.completed_iff c.translation.selected.whole, completed_iff_exec c.artifact.found]
  constructor
  · rintro ⟨out, ⟨k, run⟩, result⟩
    exact ⟨k, out, run, result⟩
  · rintro ⟨k, out, run, result⟩
    exact ⟨out, ⟨k, run⟩, result⟩

theorem source_iff (h : Legal c.artifact xs) (admit : Admitted c.artifact.call ctrl) (ready : Ready c.artifact.call dst caller) :
    (∃ fuel, run c.artifact.call ctrl canonical xs dst caller fuel = .returned status out) ↔
      ∃ v, Published caller dst v status out ∧ Meaning c policy mem xs v := by
  simp only [selected_iff]
  exact reference_iff h admit ready _ _

end ViveProofs.Exports.Floating
