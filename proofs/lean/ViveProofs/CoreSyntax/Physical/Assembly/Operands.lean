-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Foreign
import ViveProofs.CoreSyntax.Physical.Assembly.References

/-! Every named operand binds a permitted argument or length.
    Every fresh output occurs as a complete reference in the variant. -/
namespace ViveProofs.CoreSyntax.Physical.Assembly
open Vive.Core (Slot)
open Vive.Core.Assembly (Variant)
open Vive.Core.Foreign (checkOperands)

def Known (names refs : List String) := ∀ x ∈ refs, x ∈ names
def Publishes (args : List Slot) (refs : List String) := ∀ s ∈ args, s.live = false → s.name ∈ refs

def Operands (args : List Slot) (names : List String) (v : Variant) :=
  ∃ refs, References v.instructions.toList refs ∧ Known names refs ∧ Publishes args refs

private theorem known_iff {refs names : List String} : refs.find? (!names.contains ·) = none ↔ Known names refs := by
  simp [Known]

private theorem fresh_iff {args : List Slot} {refs : List String} :
    args.find? (fun s => !s.live && !refs.contains s.name) = none ↔ Publishes args refs := by
  simp [Publishes]

theorem Operands.check (h : Operands args names v) : checkOperands args names v = .ok () := by
  obtain ⟨refs,read,known,fresh⟩ := h
  simp only [checkOperands,references_iff.mpr read,known_iff.mpr known,fresh_iff.mpr fresh,pure_bind]
  rfl

theorem operands_iff : checkOperands args names v = .ok () ↔ Operands args names v := by
  refine ⟨fun h => ?_,Operands.check⟩
  cases source : v.references? with
  | none => simp [checkOperands,source] at h
  | some refs =>
    cases names_ : refs.find? (!names.contains ·) with
    | some other => simp only [checkOperands,source,names_] at h; contradiction
    | none =>
      cases pos : args.find? (fun s => !s.live && !refs.contains s.name) with
      | some missing => simp only [checkOperands,source,names_,pos] at h; contradiction
      | none => exact ⟨refs,references_iff.mp source,known_iff.mp names_,fresh_iff.mp pos⟩

theorem Operands.output (h : Operands args names v) (arg : s ∈ args) (fresh : s.live = false) :
    ∃ text ∈ v.instructions.toList, Written s.name text.toList := by
  obtain ⟨_,read,_,slots⟩ := h
  exact read.written (slots s arg fresh)

theorem Operands.emitted (h : Operands args names v) :
    let used := v.references?.getD []
    References v.instructions.toList used ∧ Known names used ∧ Publishes args used := by
  obtain ⟨refs,r,more⟩ := h
  rw [references_iff.mpr r]
  exact ⟨r,more⟩

theorem incomplete (h : v.references? = none) :
    checkOperands args names v = .error "unterminated named assembly operand" := by
  simp [checkOperands,h]; rfl

end ViveProofs.CoreSyntax.Physical.Assembly
