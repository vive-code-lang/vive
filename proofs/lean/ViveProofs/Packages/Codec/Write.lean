-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Archive

namespace ViveProofs.Packages.Codec
open Lean (fromJson? toJson)
open Vive.Core
open scoped Vive.Compiler.Package.WordCodec

open Lean (ToJson FromJson)
variable {α : Type} [ToJson α] {f : α → α}
def SameJson (f : α → α) := ∀ x, toJson (f x) = toJson x

theorem SameJson.array (same : SameJson f) (as : Array α) : toJson (as.map f) = toJson as := by
  change Lean.Json.arr ((as.map f).map toJson) = Lean.Json.arr (as.map toJson)
  have eq : toJson ∘ f = toJson := funext same
  rw [Array.map_map,eq]

theorem SameJson.list (same : SameJson f) (ls : List α) : toJson (ls.map f) = toJson ls := by
  change toJson (ls.map f).toArray = toJson ls.toArray
  rw [←List.map_toArray,same.array]

theorem SameJson.option (same : SameJson f) (opt : Option α) : toJson (opt.map f) = toJson opt := by
  cases opt with
  | none => rfl
  | some a => exact same a

macro "unpack_writers" : tactic =>
  `(tactic| ((conv => lhs; unpack_reader); (conv => rhs; unpack_reader)))

theorem write_line : SameJson line := fun _ => rfl
theorem write_declaration : SameJson declaration := by
  intro d
  unpack_writers
  simp only [declaration,write_line.array]
  rfl
theorem write_header : SameJson header := by
  intro m
  unpack_writers
  simp only [header,write_declaration.array]

theorem write_text : SameJson text := fun _ => rfl
theorem write_procedure : SameJson procedure := by
  intro p
  unpack_writers
  simp only [procedure,write_text.array]
theorem write_slice : SameJson slice := by
  intro s
  unpack_writers
  simp only [slice,write_procedure s.source]
theorem write_body : SameJson body := by
  intro b
  unpack_writers
  simp only [body,write_procedure b.decl]
theorem write_member : SameJson member := by
  intro m
  unpack_writers
  simp only [member,write_procedure m.signature,write_body.option]
theorem write_image : SameJson image := by
  intro u
  unpack_writers
  simp only [image,write_header.list,write_slice.list,write_member.list]
theorem write_initializers : SameJson initializers := by
  intro t
  unpack_writers
  simp only [initializers,write_body.list]

theorem write_recipe : SameJson recipe := by
  intro r
  unpack_writers
  have opt (v : Option Vive.Compiler.Package.Initializers) :
      Lean.Json.opt "initializers" (v.map initializers) = Lean.Json.opt "initializers" v := by
    cases v with
    | none => rfl
    | some t => exact congrArg (fun js => [("initializers",js)]) (write_initializers t)
  simp only [recipe,write_body.list,opt]

/-- Two reconstructed declarations compare equal precisely when their JSON values are equal. -/
def ExactComparison [BEq α] (value : α → α) :=
  ∀ a b, value a == value b ↔ toJson a = toJson b

private theorem exactComparison [FromJson α] [BEq α] [LawfulBEq α]
    (read : Reconstruct value) (write : SameJson value) : ExactComparison (α := α) value := by
  intro a b
  rw [beq_iff_eq]
  constructor
  · intro eq
    rw [←write a,←write b,eq]
  · intro eq
    exact Except.ok.inj ((read a).symm.trans ((congrArg fromJson? eq).trans (read b)))

theorem compare_procedure : ExactComparison procedure := exactComparison read_procedure write_procedure
theorem compare_body : ExactComparison body := exactComparison read_body write_body
theorem compare_slice : ExactComparison slice := exactComparison read_slice write_slice
theorem compare_header : ExactComparison header := exactComparison read_header write_header

private theorem compare_identity [FromJson α] [BEq α] [LawfulBEq α] [Roundtrip α] :
    ExactComparison (α := α) id := exactComparison Roundtrip.restored fun _ => rfl

theorem compare_worker : ExactComparison (α := LinkedWorker) id := compare_identity
theorem compare_record : ExactComparison (α := Record) id := compare_identity
theorem compare_resident : ExactComparison (α := String × ResidentCall) id := compare_identity

end ViveProofs.Packages.Codec
