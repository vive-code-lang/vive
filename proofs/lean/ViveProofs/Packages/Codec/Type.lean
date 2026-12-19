-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Types.Rendering.Numbers
import Vive.Compiler.Package.Codec.Type
import Vive.Core.Reference.ObjectCodec.Parts

namespace ViveProofs.Packages.Codec
open Lean Vive Vive.Core Vive.Compiler.Package.TypeCodec

theorem domain (d : IntDomain) : fromJson? (toJson d) = .ok d := by
  cases d with
  | mk r lo hi => cases r with | mk signed_ width => cases width <;> cases signed_ <;> rfl

private theorem integerType (i : IntType) : fromJson? (toJson i) = .ok i := by
  cases i with
  | structural d => cases d with | mk r lo hi => cases r with | mk s w => cases w <;> cases s <;> rfl
  | fixed n r => cases r with | mk s w => cases w <;> cases s <;> rfl
  | interval => rfl

theorem host (kind : HostView.Kind) : fromJson? (toJson kind) = .ok kind := by
  cases kind <;> try rfl
  rename_i e; cases e <;> rfl

private theorem unary (f : Ty → Ty) (h : reader.decode (write x) = some x) : (reader.decode (write x)).map f = some (f x) := by
  rw [h]; rfl

private theorem structure_ [FromJson α] [ToJson α] (f : α → Ty) (h : fromJson? (toJson x) = .ok x) :
    ((fromJson? (toJson x)).toOption).map f = some (f x) := by rw [h]; rfl

section
attribute [local irreducible] PackedFormat.parse?
private theorem packedType (w : Bool) (f : PackedFormat) :
    reader.decode (write (Ty.packedBytes w f)) = some (.packedBytes w f) := by
  open Vive.Compiler.Package.TreeCodec in
  have read (name : String) : reader.decode (object "packedBytes" [("writable",toJson w),("format",toJson name)]) =
      (PackedFormat.parse? name >>= fun fmt => some (Ty.packedBytes w fmt)) := by
    rw [Vive.Compiler.Package.TreeCodec.Reader.decode]
    cases w <;> rfl
  rw [write, read, ViveProofs.CoreSyntax.Types.Rendering.format_readback]
  rfl
end

set_option maxRecDepth 2048 in
private theorem decoded (ty : Ty) : reader.decode (write ty) = some ty := by
  induction ty using Ty.rec (motive_2 := fun ts => (ts.map write).mapM reader.decode = some ts)
  case nil => rfl
  case cons t ts ht hs => rw [List.map_cons,List.mapM_cons,ht,hs]; rfl
  case packedBytes w f => exact packedType w f
  all_goals rw [Vive.Compiler.Package.TreeCodec.Reader.decode,write]
  case integer d => exact structure_ Ty.integer (integerType d)
  case host k => exact structure_ Ty.host (host k)
  case fp p => cases p <;> rfl
  case array n t ih =>
    change ((reader.decode (write t)) >>= fun x => some (Ty.array n x)) = _
    rw [ih]; rfl
  case arrayPrefix n t ih =>
    change ((reader.decode (write t)) >>= fun x => some (Ty.arrayPrefix n x)) = _
    rw [ih]; rfl
  case view w t ih =>
    change ((reader.decode (write t)) >>= fun x => some (Ty.view w x)) = _
    rw [ih]; rfl
  case named n ts ih =>
    rw [← List.foldl_map, List.foldl_push, Array.empty_append]
    change (((ts.map write).attach.mapM fun c => reader.decode c.val) >>= fun xs => some (Ty.named n xs)) = _
    rw [Reference.ObjectCodec.attached,ih]; rfl
  case cell t ih => exact unary Ty.cell ih
  case buf t ih => exact unary Ty.buf ih
  case slots t ih => exact unary Ty.slots ih
  case compact t ih => exact unary Ty.compact ih
  case ref t ih => exact unary Ty.ref ih
  case slice t ih => exact unary Ty.slice ih
  case destinations t ih => exact unary Ty.destinations ih
  case destination t ih => exact unary Ty.destination ih
  all_goals rfl

theorem type_roundtrip (t : Ty) : fromJson? (toJson t) = .ok t := by
  change reader.read (write t) = _
  rw [Vive.Compiler.Package.TreeCodec.Reader.read,decoded]

theorem type_present (t : Ty) : toJson t ≠ Json.null := by
  change write t ≠ Json.null
  cases t <;> rw [write] <;> intro h <;> cases h

end ViveProofs.Packages.Codec
