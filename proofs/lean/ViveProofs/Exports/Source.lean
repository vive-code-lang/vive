-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Export
import ViveProofs.Renderer.Control.Public
import ViveProofs.Renderer.Shared.Wrapper
import ViveProofs.Exports.Projection
import ViveProofs.Exports.Emission
import ViveProofs.Specification.Refinement

/-! Connect the emitted public C function and its private worker to
    the source interpretation of the selected entry. The evidence
    refers to both function texts in the same actual translation unit. -/
namespace ViveProofs.Exports
open Vive.Core Reference Native.ScalarC
open Vive.C.Scalar
open Vive.Compiler.Correspondence

abbrev Artifact (source : Checked) (root : String) (action : Result Vive.C.Export) (family : BodyFamily := Bodies) :=
  Vive.Compiler.Rendered.Artifact source root action family

abbrev Certified (s : Surface.Selected input src catalog root) (r : Request) (mode := Vive.Compiler.Rendered.Groups.Mode.single) :=
  Artifact s.graph root (r.emit input root) mode.family

/-- Emit using the ordinary group exporter, inspect the complete definitions
    and obtain the selected worker's typing. -/
def certify (s : Surface.Selected input src catalog root) (r : Request) (mode := Vive.Compiler.Rendered.Groups.Mode.single) : Result (Certified s r mode) :=
  Vive.Compiler.Rendered.readExport input s.graph root r (mode := mode)

variable {s : Surface.Selected input src catalog root} (c : Certified s r mode)

theorem Certified.definitions : c.call.text ∈ c.product.unit.definitions ∧
    c.call.image.definition.text ∈ c.product.unit.definitions ∧ c.call.adapter.name = r.symbol ∧
    Authorized s.graph r.options.trusted := by
  obtain ⟨_, trace⟩ := selected (s := s) c.emitted
  exact ⟨List.mem_of_getLast? c.call.last,c.call.image.definition.member,c.call.named.trans trace.symbol,trace.allowed⟩

section Artifact
variable (c : Artifact source root action family)

/-- Run the complete C definitions witnessed in the product. The result
    carries the caller's memory for success and refusal. -/
def Artifact.run (xs : List Int) (dst : Nat) (caller : Store) (fuel : Nat) : Status :=
  Shared.runExport c.call.text c.call.image.definition.text xs dst caller fuel c.product.unit.definitions

theorem Artifact.isolated : c.run xs dst caller fuel =
    runExport c.call.text c.call.image.definition.text xs dst caller fuel c.product.unit.definitions := by
  rw [Artifact.run,Renderer.Shared.export_eq]

/-- The result is the same on the graph with the original C labels.
    This includes the private copies of a structured loop body. -/
theorem Artifact.physical : Renderer.Control.Preserved (c.run xs dst caller fuel)
    (runExport c.call.text c.call.image.definition.text xs dst caller fuel c.product.unit.definitions Parser.parsePhysical) := by
  rw [c.isolated]
  exact Renderer.Control.public_ _ _

theorem Artifact.append (c : Artifact source root action) (bound : Carriers c.call.inputs xs) :
    runExport c.call.text c.call.image.definition.text xs dst caller fuel (c.product.unit.definitions ++ more) =
      c.run xs dst caller fuel := by
  obtain ⟨_, typed⟩ := c.typed
  rw [c.isolated]
  exact extension c.call typed bound

theorem Artifact.refuses_input (bound : Carriers c.call.inputs xs) (bad : valid c.call.inputs xs = false) :
    c.run xs dst caller fuel = .returned false caller := by
  rw [c.isolated]
  exact rejects c.call bound bad

theorem Artifact.agreement (c : Artifact source root action) (bound : Carriers c.call.inputs xs) (good : valid c.call.inputs xs)
    (dstReady : Writable c.call.adapter.result dst caller) (fuel : Nat) :
    Behavior c.call.adapter.result c.call.inputs.length dst caller m
      (Machine.exec c.target policy fuel (Machine.frame c.call.image.proc (arguments c.call.inputs xs)) [] m)
      (c.run xs dst caller fuel) := by
  obtain ⟨_, typed⟩ := c.typed
  rw [c.isolated]
  exact behavior c.call typed bound good dstReady fuel

theorem completed_iff_exec {p : Checked} (found : p.findProc? root = some q) :
    Specification.Completed p root policy Provider.closed args m () (some (ok,slots)) n () ↔
      ∃ fuel, Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (.returned ok slots,n) := by
  constructor
  · rintro ⟨_, stop, here, ran, out⟩
    cases Option.some.inj (here.symm.trans found)
    cases stop with
    | fault _ => cases out
    | returned _ _ =>
      cases out
      exact ran.closed.2
  · rintro ⟨fuel, ran⟩
    exact ⟨q,_,found,Provider.Execution.of_exec ran,rfl⟩

private theorem Artifact.target_iff (mode : Vive.Compiler.Rendered.Groups.Mode) (c : Artifact source root action mode.family) (bound : Carriers c.call.inputs xs) (good : valid c.call.inputs xs)
    (dstReady : Writable c.call.adapter.result dst caller) :
    (∃ fuel out, c.run xs dst caller fuel = .returned ok out ∧ hostResult dst ok out = bits) ↔
      Answer c.target root policy (arguments c.call.inputs xs) m c.call.inputs.length ok bits := by
  simp only [Answer, AnswerWith, completed_iff_exec c.call.image.selected,c.isolated]
  obtain ⟨_,typed⟩ := c.typed
  have agree := behavior_within (m := m) (policy := policy) mode c.call typed bound good dstReady
  constructor
  · rintro ⟨fuel, out, ran, observed⟩
    obtain ⟨n,_,_,h⟩ := agree fuel
    rw [ran] at h
    obtain ⟨slots, done, actual⟩ := h
    exact ⟨slots,⟨n,done⟩,actual.same.symm.trans observed⟩
  · rintro ⟨slots, ⟨fuel,done⟩, observed⟩
    obtain ⟨n,low,_,h⟩ := agree fuel
    obtain ⟨out,ran,actual⟩ := h.returned (Library.more done low)
    exact ⟨fuel,out,ran,actual.same.trans observed⟩

theorem Artifact.within_iff (mode : Vive.Compiler.Rendered.Groups.Mode) (c : Artifact source root action mode.family) (bound : Carriers c.call.inputs xs) (good : valid c.call.inputs xs)
    (dstReady : Writable c.call.adapter.result dst caller) :
    (∃ fuel out, c.run xs dst caller fuel = .returned ok out ∧ hostResult dst ok out = bits) ↔
      Answer source root policy (arguments c.call.inputs xs) m c.call.inputs.length ok bits := by
  exact (Artifact.target_iff mode c bound good dstReady).trans (answers_iff c bound).symm

theorem Artifact.selected_iff (c : Artifact source root action) (bound : Carriers c.call.inputs xs) (good : valid c.call.inputs xs)
    (dstReady : Writable c.call.adapter.result dst caller) :
    (∃ fuel out, c.run xs dst caller fuel = .returned ok out ∧ hostResult dst ok out = bits) ↔
      Answer source root policy (arguments c.call.inputs xs) m c.call.inputs.length ok bits :=
  Artifact.within_iff .single c bound good dstReady

end Artifact

/-- A public status and the published word are possible in the emitted C
    exactly when the expanded source returns that status and scalar result.
    The two executions have their own instruction budgets. -/
theorem Certified.source_iff (bound : Carriers c.call.inputs xs) (good : valid c.call.inputs xs)
    (dstReady : Writable c.call.adapter.result dst caller) :
    (∃ fuel out, c.run xs dst caller fuel = .returned ok out ∧ hostResult dst ok out = bits) ↔
      ∃ slots, Specification.Completed s.whole.meaning root policy Provider.closed
        (arguments c.call.inputs xs) m () (some (ok,slots)) m () ∧ sourceResult c.call.inputs.length ok slots = bits := by
  simpa only [Answer, AnswerWith, Specification.completed_iff s.whole] using Artifact.within_iff mode c bound good dstReady

def Occurs (text source : String) := ∃ before after_ : String, source = before ++ text ++ after_

private theorem first (text : String) : Occurs text text := ⟨"", "", by simp⟩

private theorem Occurs.more (h : Occurs text left) (right : String) : Occurs text (left ++ right) := by
  obtain ⟨b, a, rfl⟩ := h
  exact ⟨b, a ++ right, String.append_assoc ..⟩

private theorem serial (sep acc : String) (xs : List String) (h : Occurs text acc ∨ text ∈ xs) :
    Occurs text (String.intercalate.go acc sep xs) := by
  induction xs generalizing acc with
  | nil => simpa [String.intercalate.go] using h
  | cons x xs ih =>
    rw [String.intercalate.go]
    apply ih
    rcases h with now | later
    · exact .inl ((now.more sep).more x)
    rcases List.mem_cons.mp later with same | rest
    · exact .inl ⟨acc ++ sep, "", by simp [same]⟩
    · exact .inr rest

theorem Occurs.trans (a : Occurs text part) (b : Occurs part source) : Occurs text source := by
  obtain ⟨x,y,rfl⟩ := a
  obtain ⟨pre,post,rfl⟩ := b
  exact ⟨pre++x,y++post,by simp [String.append_assoc]⟩

theorem member_text (sep : String) (parts : List String) (member : text ∈ parts) :
    Occurs text (String.intercalate sep parts) := by
  cases parts with
  | nil => simp at member
  | cons head tail =>
    apply serial
    rcases List.mem_cons.mp member with rfl | rest
    · exact .inl (first _)
    · exact .inr rest

theorem unit_piece (unit : Vive.C.TranslationUnit) (part : text ∈ unit.declarations ++ unit.definitions) :
    Occurs text unit.render := (member_text _ _ part).more _

theorem inUnit (unit : Vive.C.TranslationUnit) (h : text ∈ unit.definitions) : Occurs text unit.render :=
  unit_piece unit (List.mem_append_right _ h)

theorem Artifact.code (c : Artifact graph root action family) :
    Occurs c.call.text c.product.code ∧ Occurs c.call.image.definition.text c.product.code :=
  ⟨inUnit _ (List.mem_of_getLast? c.call.last), inUnit _ c.call.image.definition.member⟩


end ViveProofs.Exports
