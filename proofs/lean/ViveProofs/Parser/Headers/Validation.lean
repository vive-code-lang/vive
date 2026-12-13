-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Schema
import ViveProofs.Parser.Cursor
import Vive.Identifier.Distinct

/-! Source invariants checked before projection into a Core signature.
    Success places that reuse inputs are either absent result sites
    or taken inputs of matching type. Both completion lists and the
    complete formal allocation have unique names. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface.Frame.Logical (Parameter Schema)

def FitsSuccess (p : Schema) (x : Parameter) :=
  ∀ y, p.known[x.name]? = some y → (y.mode = "out" ∨ y.mode = "take") ∧ x.ty = y.ty

def FitsFailure (p : Schema) (x : Parameter) :=
  (∀ y, p.known[x.name]? = some y → y.ty = x.ty) ∧
  (∀ y ∈ p.outputs, y.name = x.name → y.ty = x.ty)

structure Legal (p : Schema) : Prop where
  unshadowed : ∀ x ∈ p.added, x.name ∉ p.inputs.filterMap (·.inputPath.head?)
  trailingResults : ∀ x ∈ p.outputs.dropWhile (·.defaultValue?.isNone), x.defaultValue?.isSome
  success : ∀ x ∈ p.outputs, FitsSuccess p x
  error : ∀ x ∈ p.errors, FitsFailure p x
  allocated : ((p.declared ++ p.added).map Parameter.name).Nodup
  outputs : (p.outputs.map Parameter.name).Nodup
  failure : p.failure.Nodup
  returned : ∀ f ∈ p.failure, f ∈ p.allowed

theorem success_iff : p.successFits x ↔ FitsSuccess p x := by
  unfold Schema.successFits FitsSuccess
  cases p.known[x.name]? <;> simp

theorem error_iff : p.failureFits x ↔ FitsFailure p x := by
  unfold Schema.failureFits FitsFailure
  cases p.known[x.name]? <;> simp

private theorem each_iff {xs : List α} : Reads (Schema.each site xs ok message) s u t ↔
    (∀ x ∈ xs, ok x = true) ∧ s = t := by
  cases u
  have all : (∀ x ∈ xs, ok x = true) ↔ xs.find? (!ok ·) = none := by simp
  rw [all]
  unfold Schema.each
  cases xs.find? (!ok ·) <;> simp

private theorem distinct_iff : Reads (Schema.distinctNames site kind names) s u t ↔ names.Nodup ∧ s = t := by
  cases u
  unfold Schema.distinctNames
  rw [← Vive.Identifier.distinct_iff (kind := kind) (name := toString) (u := ())]
  cases Vive.Identifier.distinct kind names <;> simp

theorem validate_iff : Reads (Schema.validate p site) s u t ↔ Legal p ∧ s = t := by
  cases u
  simp [Schema.validate,Schema.trailingDefaults,Std.HashSet.contains_ofList,each_iff,reads_ite,success_iff,error_iff,distinct_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨fresh,results,success,error,allocation,outputs,failure,ret,rfl⟩
    exact ⟨⟨by simpa using fresh,results,success,error,by simpa using allocation,outputs,failure,ret⟩,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨by simpa using h.unshadowed,h.trailingResults,h.success,h.error,by simpa using h.allocated,h.outputs,h.failure,h.returned,rfl⟩

theorem Legal.inputs (h : Legal s) : (s.declared.map Parameter.name).Nodup := by
  have n := h.allocated
  rw [List.map_append] at n
  exact (List.pairwise_append.mp n).1

end ViveProofs.Parser.Headers
