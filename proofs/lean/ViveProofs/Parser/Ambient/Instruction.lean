-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Ambient.Policy
import ViveProofs.Parser.Ambient.Primitive
import ViveProofs.Parser.Ambient.Qualification

/-! Ambient instruction selection on original qualified spellings.
    Ordered regions consume their leading policy token. -/
namespace ViveProofs.Parser.Ambient
open Vive.Core (ExpressionPolicy AmbientOp)
open Vive.IEEE (Precision)
open Vive.Source.Ambient (operation ambientFormulas)

inductive Instruction (p : Precision) : String → List String → AmbientOp → Prop
  | primitive (h : Primitive p name op) : Instruction p name [] op
  | formula (h : Forms p words false x []) : Instruction p "expr" words (.expression p x)
  | strict (h : Call p .strictCall words op) : Instruction p "call_expr" words op
  | native (h : Call p .nativeCall words op) : Instruction p "native_expr" words op
  | ordered (h : Call p .orderedRegion words op) : Instruction p "region_expr" ("ordered"::words) op
  | region (ordinary : ∀ rest, words ≠ "ordered" :: rest) (h : Call p .region words op) :
      Instruction p "region_expr" words op

def Operation (text : String) (words : List String) (op : AmbientOp) :=
  ∃ p name, Qualified text p name ∧ Instruction p name words op

theorem Instruction.read (q : Qualified text p name) (h : Instruction p name words op) :
    operation text words = .ok op := by
  simp only [operation,qualified_iff.mpr q]
  cases h with
  | primitive h =>
    have valid := h.read
    split <;> first | contradiction | simp [valid,result_pure,bind,Except.bind]
  | formula h => simp [forms_iff.mpr h,result_pure,bind,Except.bind]
  | strict h | native h | ordered h => exact call_iff.mpr h
  | region ordinary h =>
    simp only
    exact call_iff.mpr h

theorem Operation.read (h : Operation text words op) : operation text words = .ok op := by
  obtain ⟨_,_,q,b⟩ := h
  exact b.read q

theorem instruction (h : operation text words = .ok op) : Operation text words op := by
  unfold operation at h
  split at h
  · rename_i p name parts
    refine ⟨p,name,qualified_iff.mp parts,?_⟩
    split at h
    · simp only [result_map,CoreSyntax.Header.bind_iff,result_pure,Except.ok.injEq,Prod.exists,forms_iff] at h
      obtain ⟨x,xs,forms,rfl⟩ := h
      have one := forms.single
      subst xs
      exact .formula forms
    · exact .strict (call_iff.mp h)
    · exact .native (call_iff.mp h)
    · split at h
      · exact .ordered (call_iff.mp h)
      · exact .region (by assumption) (call_iff.mp h)
    · split at h
      · rename_i value prim
        cases words <;> simp [result_pure,result_throw,bind,Except.bind] at h
        subst op
        exact .primitive (primitive prim)
      · contradiction
  · contradiction

theorem operation_iff : operation text words = .ok op ↔ Operation text words op := ⟨instruction,Operation.read⟩

theorem primitive_operation : AmbientOp.operation? text = some op ↔ ∃ p name, Qualified text p name ∧ Primitive p name op := by
  simp [AmbientOp.operation?,Option.bind_eq_some,Prod.exists,qualified_iff,primitive_iff]

theorem group_iff : operation text words = .ok (.expressionGroup p x y rest) ↔
    text = p.spelling ++ ".native_expr" ∧ Forms p words true x (y::rest) := by
  rw [operation_iff]
  constructor
  · rintro ⟨q,name,head,decl⟩
    cases decl with
    | primitive h => cases h
    | strict h | ordered h | region _ h => cases h
    | native h =>
      cases h with | group forms =>
        refine ⟨?_,forms⟩
        simpa [String.append_assoc] using head.1
  · rintro ⟨rfl,forms⟩
    exact ⟨p,"native_expr",⟨by simp [String.append_assoc],by decide⟩,.native (.group forms)⟩

end ViveProofs.Parser.Ambient
