-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Fields
import Vive.Core.Check.Resolve.References

/-! Length and capacity of built-in storage descriptors.
    A nominal product uses its own declared field of the
    same spelling through ordinary field projection. -/
namespace ViveProofs.CoreSyntax.StorageOp.ReferenceOp
open Vive.Core
open Check (storageMeasure?)
open Vive.Compiler.Correspondence.Framed

inductive Measure : Ty → String → (Nat → Nat → Op) → Prop where
  | view : Measure (.view w t) "len" Operation.len
  | array : Measure (.array n t) "len" Operation.len
  | arrayRef : Measure (.ref (.array n t)) "len" Operation.len
  | slots : Measure (.slots t) "len" Operation.slen
  | slotsRef : Measure (.ref (.slots t)) "len" Operation.slen
  | available : Measure (.slots t) "capacity" Operation.scap
  | availableRef : Measure (.ref (.slots t)) "capacity" Operation.scap
  | capacity : Measure (.buf t) "capacity" Operation.capacity
  | capacityRef : Measure (.ref (.buf t)) "capacity" Operation.capacity
  | owner : Measure .owner "len" Operation.len
  | ownerRef : Measure (.ref .owner) "len" Operation.len
  | span : Measure .span "len" Operation.len
  | bytes : Measure .bytes "len" Operation.len
  | mutable : Measure .mutbytes "len" Operation.len
  | slice : Measure (.slice t) "len" Operation.len
  | buffer : Measure (.buf t) "len" Operation.len
  | bufferRef : Measure (.ref (.buf t)) "len" Operation.len
  | compact : Measure (.compact t) "len" Operation.len
  | compactRef : Measure (.ref (.compact t)) "len" Operation.len

theorem measure_iff : (storageMeasure? ty key).map StorageMeasure.op = some f ↔ Measure ty key f := by
  constructor
  · intro hit
    unfold storageMeasure? at hit
    split at hit <;> try contradiction
    all_goals split at hit <;> cases hit <;> constructor
  · intro h; cases h <;> rfl

theorem measured (hit : storageMeasure? ty key = some z) : Measure ty key z.op :=
  measure_iff.mp (by rw [hit]; rfl)

theorem Measure.keyName (h : Measure ty key f) : Header.Name key := by
  have names : Header.Name "len" ∧ Header.Name "capacity" := by
    unfold Header.Name Grammar.Lexical.Name Grammar.Lexical.Subsequent Grammar.Lexical.Initial
    dsimp; decide
  cases h <;> first | exact names.1 | exact names.2

private theorem product (fields : FieldLoan.Layout rs origin t (label::rest) ids leaf) :
    ∃ name args, t = Ty.named name args := by
  cases fields with
  | field d _ => obtain ⟨n,args,_,_,eq,_⟩ := d; exact ⟨n,args,eq⟩

theorem Measure.apart (h : Measure ty k f) (route : Fields.Route rs origin ty (k::fields) path leaf) : False := by
  obtain ⟨n,a,eq⟩ := product route.2
  cases h <;> cases eq

theorem unclaimed (route : Fields.Route rs origin ty (k::fields) path leaf) : storageMeasure? ty k = none := by
  cases h : storageMeasure? ty k with
  | none => rfl
  | some f => exact ((measured h).apart route).elim

end ViveProofs.CoreSyntax.StorageOp.ReferenceOp
