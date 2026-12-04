-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Implementation.Transfer.Terms
import ViveProofs.Effects.Package.Catalog.Types

/-! Type definitions round-trip with their exact domain bounds,
    field and variant order, payload names and finalizer. The logical
    reader recreates source tokens at its archive position. -/
namespace ViveProofs.Inference.Package.Nominal
open Vive.Surface Vive.Surface.Package

open Lean (fromJson? toJson)
open Implementation.Transfer (token restored type_transfer)

private def field (p : Token × TypeRef) := (token p.1,restored p.2)
private def variant (p : Token × Array TypeRef) := (token p.1,p.2.map restored)

def shape : DeclValue → DeclValue
  | .record fs => .record (fs.map field)
  | .sum vs => .sum (vs.map variant)
  | .resource fin => .resource (fin.map token)
  | v => v

def nominal (v : DeclValue) : Prop := Effects.Package.Catalog.nominal v

private theorem mapped (write : α → β) (read : β → Result γ) (g : α → γ)
    (item : ∀ x, read (write x) = .ok (g x)) (xs : Array α) :
    (xs.map write).mapM read = .ok (xs.map g) := by
  have rows (ys : List α) : (ys.map write).mapM read = .ok (ys.map g) := by
    induction ys <;> simp_all [bind,Except.bind,pure,Except.pure]
  rw [Array.mapM_eq_mapM_toList,Array.toList_map,rows,←Array.toList_map]
  rfl

private theorem fields_json (xs : Array (String × Lean.Json)) : fromJson? (toJson xs) = .ok xs := by
  change (xs.map toJson).mapM fromJson? = .ok xs
  simpa using mapped toJson fromJson? id (fun x => by cases x; rfl) xs

private theorem variant_json (p : String × Array Lean.Json) : fromJson? (toJson p) = .ok p := by
  obtain ⟨a,b⟩ := p
  change ((fromJson? (toJson b) : Result (Array Lean.Json)).map ULift.up >>= (fun t => pure (a,t.down))) = _
  rw [Json.documents]
  rfl

private theorem variants_json (xs : Array (String × Array Lean.Json)) : fromJson? (toJson xs) = .ok xs := by
  change (xs.map toJson).mapM fromJson? = .ok xs
  simpa using mapped toJson fromJson? id variant_json xs

private def packField (p : Token × TypeRef) := (p.1.text,typeToJson p.2)
private def readField (p : String × Lean.Json) : Result (Token × TypeRef) := do
  return (textToken p.1, ← typeFromJson p.2)

private def packVariant (p : Token × Array TypeRef) := (p.1.text,p.2.map typeToJson)
private def readVariant (p : String × Array Lean.Json) : Result (Token × Array TypeRef) := do
  return (textToken p.1, ← p.2.mapM typeFromJson)

private theorem record (xs : Array (Token × TypeRef)) :
    typeDeclFrom (.arr #[.str "record",toJson (xs.map packField)]) = .ok (shape (.record xs)) := by
  change (do let fs ← fromJson? (α := Array (String × Lean.Json)) (toJson (xs.map packField)); return DeclValue.record (← fs.mapM readField)) =
    .ok (.record (xs.map field))
  have each (p : Token × TypeRef) : readField (packField p) = .ok (field p) := by
    cases p
    simp [readField,packField,type_transfer]; rfl
  rw [fields_json]
  simp [bind,Except.bind,mapped _ _ _ each,pure,Except.pure]

private theorem sum (xs : Array (Token × Array TypeRef)) :
    typeDeclFrom (.arr #[.str "sum",toJson (xs.map packVariant)]) = .ok (shape (.sum xs)) := by
  change (do let vs ← fromJson? (α := Array (String × Array Lean.Json)) (toJson (xs.map packVariant)); return DeclValue.sum (← vs.mapM readVariant)) =
    .ok (.sum (xs.map variant))
  have each (p : Token × Array TypeRef) : readVariant (packVariant p) = .ok (variant p) := by
    cases p
    simp [readVariant,packVariant,mapped _ _ _ type_transfer]; rfl
  rw [variants_json]
  simp [bind,Except.bind,mapped _ _ _ each,pure,Except.pure]

theorem shape_iff (d : Decl) : typeDeclFrom (typeDeclJson d) = .ok v ↔ nominal d.value ∧ v = shape d.value := by
  have yes (h : nominal d.value) : typeDeclFrom (typeDeclJson d) = .ok (shape d.value) := by
    unfold typeDeclJson
    cases data : d.value <;> simp only [data,nominal,Effects.Package.Catalog.nominal,Bool.false_eq_true] at h
    case domain => rfl
    case record xs => exact record xs
    case sum xs => exact sum xs
    case resource fin => cases fin <;> rfl
  by_cases h : nominal d.value
  · simp [yes h,h,eq_comm]
  · simp only [h,false_and,iff_false]
    unfold typeDeclJson
    cases data : d.value <;> simp [data,nominal,Effects.Package.Catalog.nominal,Bool.false_eq_true] at h <;> intro bad <;> contradiction

theorem children_restored (r : TypeRef) : typeChildren (restored r) = typeChildren r := by cases r <;> rfl

def replica (n : String) (d : Decl) : Decl := {name := textToken n,isPublic := d.isPublic,value := shape d.value}

theorem children_replica (n : String) (d : Decl) : declChildren (replica n d) = declChildren d := by
  unfold declChildren replica
  cases d.value <;> simp [shape,field,variant,Array.toList_map,List.flatMap_map,children_restored]

end ViveProofs.Inference.Package.Nominal
