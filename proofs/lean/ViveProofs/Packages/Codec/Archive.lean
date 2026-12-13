-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Operation
import ViveProofs.Packages.Codec.Procedure
import Vive.Compiler.Package.Normalized
import Vive.Compiler.Package.Plan
import ViveProofs.Packages.Codec.Catalog

namespace ViveProofs.Packages.Codec
open Lean (fromJson? toJson)
open Vive.Core
open scoped Vive.Compiler.Package.WordCodec

open Vive.Compiler.Package (FrameMasks Body)

attribute [local simp] lookup_optional optional_default List.lookup_append

record_codec Footprint
payload_codec Footprint
variant_codec AccessPayload
record_codec ExactAccess
payload_codec ExactAccess
record_codec ReturnBounds.Fact
record_codec ReturnBounds.Summary
payload_codec ReturnBounds.Summary
record_codec LoanSplit
payload_codec LoanSplit
record_codec EarlySuccess
payload_codec EarlySuccess
record_codec CallSummary
payload_codec CallSummary
variant_codec Requirements.Property
variant_codec Requirements.IntegerLimit
record_codec ProcInstance
payload_codec ProcInstance
variant_codec Requirements.Predicate
variant_codec Requirements.Origin
record_codec Requirements.Use

open Vive.Compiler.Package.MaskDeltas in
instance : Roundtrip FrameMasks where
  restored x := by
    let xs : Array Nat := x
    change fromJson? (α := FrameMasks)
      (if xs.all (· < UInt64.size) then toJson xs else Lean.Json.mkObj [("xor64",toJson (encode xs))]) = .ok x
    split
    · exact Roundtrip.restored xs
    · change (fromJson? (toJson (encode xs))).map decode = _
      rw [Roundtrip.restored]
      exact congrArg Except.ok (decode_encode xs)

export Vive.Compiler.Package.Normalized (body)

private theorem signature (x : Proc) : fromJson? (toJson x) = .ok (procedure x) := read_procedure x
attribute [local simp] signature
theorem read_body : Reconstruct body := by intro x; unfold body; restore_fields
payload_codec Body
theorem body_stable (b : Body) : body (body b) = body b := by simp [body,procedure_stable]

open Vive.Compiler.Package (Body Member Recipe Initializers WordContract BoundEntry)
record_codec WordContract
record_codec BoundEntry
record_codec Native.TableShape
record_codec Native.RowImage

def member (u : Member) : Member := { u with signature := procedure u.signature, body := u.body.map body }
def image (u : Image) : Image := { u with headers := u.headers.map header, members := u.members.map member, slices := u.slices.map slice }
def initializers (t : Initializers) : Initializers := {t with bodies := t.bodies.map body}
def recipe (r : Recipe) : Recipe :=
  { r with bodies := r.bodies.map body, inlineBodies := r.inlineBodies.map body,
           initializers? := r.initializers?.map initializers }

private theorem maybeBody (b : Option Body) : fromJson? (toJson b) = .ok (b.map body) := read_body.option b
private theorem bodies (bs : List Body) : fromJson? (toJson bs) = .ok (bs.map body) := read_body.list bs
private theorem headers (hs : List Vive.Source.Module) : fromJson? (toJson hs) = .ok (hs.map header) := read_header.list hs

attribute [local simp] maybeBody bodies headers
theorem read_member : Reconstruct member := by intro x; unfold member; restore_fields
private theorem members (ms : List Member) : fromJson? (toJson ms) = .ok (ms.map member) := read_member.list ms
private theorem slices (ss : List SliceInterface) : fromJson? (toJson ss) = .ok (ss.map slice) := read_slice.list ss
attribute [local simp] members slices
theorem read_image : Reconstruct image := by intro x; unfold image; restore_fields
set_option maxHeartbeats 800000 in
theorem read_initializers : Reconstruct initializers := by intro x; unfold initializers; restore_fields
payload_codec Initializers
@[local simp] private theorem tables (t : Option Initializers) :
    fromJson? (toJson t) = .ok (t.map initializers) := read_initializers.option t

theorem read_recipe : Reconstruct recipe := by intro x; unfold recipe; restore_fields

theorem member_stable (u : Member) : member (member u) = member u := by simp [member,procedure_stable,Option.map_map,Function.comp_def,body_stable]
theorem image_stable (u : Image) : image (image u) = image u := by simp [image,List.map_map,Function.comp_def,header_stable,member_stable,slice_stable]
theorem recipe_stable (r : Recipe) : recipe (recipe r) = recipe r := by
  simp [recipe,initializers,List.map_map,Option.map_map,Function.comp_def,body_stable] <;> rfl

end ViveProofs.Packages.Codec
