-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Tree
import ViveProofs.Packages.Codec.Header

namespace ViveProofs.Packages.Codec
open Lean (fromJson? toJson)
open Vive.Core
open scoped Vive.Compiler.Package.WordCodec

variant_codec CastEvaluation
variant_codec ExpressionPolicy
variant_codec AmbientOp

/-- Every physical source declaration keeps its address and extent in the archive. -/
theorem region_source (address extent : String) :
    toJson (RegionOp.ofFields address extent) = Lean.Json.mkObj [("address",toJson address),("extent",toJson extent)] := by
  let op := RegionOp.ofFields address extent
  change (let (a,b) := op.fields
          if (op matches .lend ..) && !(RegionOp.ofFields a b matches .lend ..) then toJson (a,b)
          else Lean.Json.mkObj [("address",toJson a),("extent",toJson b)]) = _
  simp [op, RegionOp.fields_ofFields]

instance : Roundtrip RegionOp where
  restored op := by
    cases op
    case lend a b =>
      let row := Lean.Json.mkObj [("address",toJson a),("extent",toJson b)]
      have fields : fromJson? row = .ok (RegionOp.ofFields a b) := rfl
      have pair : fromJson? (toJson (a,b)) = .ok (RegionOp.lend a b) := rfl
      change fromJson? (if !(RegionOp.ofFields a b matches .lend ..) then toJson (a,b) else row) = _
      cases h : RegionOp.ofFields a b <;> simp [pair,fields,h]
      simpa [h,RegionOp.fields] using RegionOp.fields_ofFields a b
    all_goals rfl

variant_codec NativeLeaf
payload_codec NativeLeaf
variant_codec Foreign.CType
variant_codec Foreign.CInput
variant_codec Foreign.CResult
record_codec Foreign.CCall
payload_codec Foreign.CCall

def procedure (p : Proc) : Proc := { p with body := p.body.map text }

private theorem rows (xs : Array Line) : fromJson? (toJson xs) = .ok (xs.map text) := read_text.array xs
attribute [local simp] rows lookup_optional optional_default List.lookup_append
theorem read_procedure : Reconstruct procedure := by
  intro x
  unfold procedure
  restore_fields

theorem procedure_stable (p : Proc) : procedure (procedure p) = procedure p := by
  simp [procedure,Array.map_map,Function.comp_def,text_stable]
def slice (s : SliceInterface) : SliceInterface := { s with source := procedure s.source }
private theorem signature (p : Proc) : fromJson? (toJson p) = .ok (procedure p) := read_procedure p
attribute [local simp] signature
theorem read_slice : Reconstruct slice := by intro x; unfold slice; restore_fields
theorem slice_stable (s : SliceInterface) : slice (slice s) = slice s := by simp [slice,procedure_stable]

end ViveProofs.Packages.Codec
