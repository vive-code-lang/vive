-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Reference
import ViveProofs.CoreSyntax.Composition.Concrete
import ViveProofs.CoreSyntax.Headers.Frame
import ViveProofs.Parser.Family.Expansion.Source

/-! The prepared source comes from the actual two-pass family and
    fragment expansion, retaining its origin at every generated row.
    Physical declarations in the resulting composition use the
    concrete storage syntax. -/
namespace ViveProofs.CoreSyntax.Composition
open Vive.Source (expandFrame)
open Vive.Surface.Frame (Codes DeclarationFamilies Expansion)
open Vive.Core (Result TypeScope)

def Preparation (path text : String) (deps : DeclarationFamilies) (out : Option Expansion) (codes : Codes := {}) :=
  match out with
  | none => ¬ Parser.Family.Directive.Requested text ∨ Parser.Family.Expansion.Plain path text deps codes
  | some out => ∃ rs, Parser.Family.Expansion.File (some path) text deps rs codes ∧ Parser.Family.Expansion.capturedRows (some path) deps rs = out

theorem preparation_iff : expandFrame (some path) text deps codes = .ok out ↔ Preparation path text deps out codes := by
  cases out with
  | none => exact Parser.Family.Expansion.original_iff
  | some _ => exact Parser.Family.Expansion.source_iff

def generated (source : String) (out : Option Expansion) := (out.map (·.source)).getD source

structure Prepared (r : Reference s c) (path text : String) (deps : DeclarationFamilies) (types : TypeScope) (codes : Codes := {}) where
  out : Option Expansion
  expansion : Preparation path text deps out codes
  certificate : Certificate r path (generated text out) ⟨types,.prepared⟩

theorem Prepared.actual (cert : Prepared r path text deps types codes)
    (cached : Vive.Source.prepareFrame text (some path) deps exports nominalNames codes = .ok frame) : cert.out = frame.expansion := by
  have same : expandFrame (some path) text deps codes = .ok frame.expansion := by
    rcases Headers.prepareFrame_iff.mp cached with ⟨h,_,_,_,_,rfl⟩ | ⟨_,_,h,_,rfl⟩ <;> exact h
  exact Except.ok.inj ((preparation_iff.mpr cert.expansion).symm.trans same)

theorem Prepared.compiler (cert : Prepared r path text deps types codes)
    (cached : Vive.Source.prepareFrame text (some path) deps exports nominalNames codes = .ok frame) :
    Program r.rules r.storage.rules path (Headers.input text frame) ⟨types,.prepared⟩ := by
  change Program _ _ _ (generated text frame.expansion) _
  rw [← cert.actual cached]
  exact cert.certificate.program

def Reference.prepare (r : Reference s c) (path text : String) (deps : DeclarationFamilies := {}) (types : TypeScope := {})
    (codes : Codes := {}) :
    Result (Prepared r path text deps types codes) := do
  match ok : expandFrame (some path) text deps codes with
  | .error reason => .error reason
  | .ok out =>
    let v ← r.read path (generated text out) ⟨types,.prepared⟩
    return ⟨out,preparation_iff.mp ok,v⟩

theorem Reference.prepare_iff (r : Reference s c) :
    (r.prepare path text deps types codes).isOk ↔ ∃ out, Preparation path text deps out codes ∧
      Program r.rules r.storage.rules path (generated text out) ⟨types,.prepared⟩ := by
  constructor
  · intro ok
    cases e : r.prepare path text deps types codes with
    | error _ => rw [e] at ok; cases ok
    | ok x => exact ⟨x.out,x.expansion,x.certificate.program⟩
  · rintro ⟨out,h,syn⟩
    have e := preparation_iff.mpr h
    have found := r.read_iff.mpr syn
    unfold prepare
    split
    · rename_i _ bad; rw [e] at bad; cases bad
    · rename_i result parsed
      cases Except.ok.inj (parsed.symm.trans e)
      cases read : r.read path (generated text out) ⟨types,.prepared⟩ with
      | error _ => rw [read] at found; cases found
      | ok _ => rfl

end ViveProofs.CoreSyntax.Composition
