-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Codec.Type
import Vive.Compiler.Package.Codec.Width
import Vive.Core.IR.Slot
import Vive.Core.IR.Grants
import Vive.Core.IR.ByteLayout
import Vive.Std.Manifest

/-! Capabilities, physical slots and literals shared by package declarations and instructions. -/
namespace Vive
open Lean
open scoped Compiler.Package.TreeCodec Compiler.Package.WordCodec

deriving instance ToJson, FromJson for Protocol.Kind
deriving instance ToJson, FromJson for Protocol.Value
deriving instance ToJson, FromJson for Channel.Side
deriving instance ToJson, FromJson for Channel.Rights
deriving instance ToJson, FromJson for AtomicLibrary.Ty
deriving instance ToJson, FromJson for Interface.Settlement.Phase
deriving instance ToJson, FromJson for ProtocolLibrary.Ty
deriving instance ToJson, FromJson for Std.Library

deriving instance ToJson, FromJson for Core.IR.Grants
deriving instance ToJson, FromJson for Core.IR.GrantSide
deriving instance ToJson, FromJson for Core.IR.GrantCut
/-- Most workers carry no protocol authority on any boundary. -/
instance : ToJson Core.IR.CapabilityFrame where
  toJson f := if f.used then
    Json.mkObj [("entry",toJson f.entry),("yes",toJson f.yes),("no",toJson f.no)]
    else Json.mkObj []

instance : FromJson Core.IR.CapabilityFrame where
  fromJson? j := do
    if j matches .obj .leaf then return {}
    return ⟨← j.getObjValAs? _ "entry",← j.getObjValAs? _ "yes",← j.getObjValAs? _ "no"⟩

deriving instance ToJson, FromJson for Core.Field
deriving instance ToJson, FromJson for Core.HostOwnedBinding
deriving instance ToJson, FromJson for Core.ValueUse
deriving instance ToJson, FromJson for Core.StorageAllocator
-- A Boolean denotes the original live or vacant method slot.
instance : ToJson Core.MethodMode where
  toJson
    | .input => .bool true
    | .output => .bool false
    | .edit => .str "edit"

instance : FromJson Core.MethodMode where
  fromJson?
    | .bool true => .ok .input
    | .bool false => .ok .output
    | .str "edit" => .ok .edit
    | _ => .error "expected a method slot mode"

deriving instance ToJson, FromJson for Core.Record
deriving instance ToJson, FromJson for Core.ByteLiteral
deriving instance ToJson, FromJson for Core.ByteSource
deriving instance ToJson, FromJson for Core.FormalBinding
/-- Package interfaces encode ordered roles separately from alternative
    parents. Keep the on-disk layout stable across compiler installations. -/
private structure SlotImage extends Core.Field where
  binding? : Option Core.FormalBinding := none
  brand? : Option Core.IR.FieldIdentity := none
  live : Bool := false
  loanFrom? : Option String := none
  otherOrigins : List String := []
  secondView? : Option String := none
  byteSource? : Option Core.ByteSource := none
  derivedForget? : Option (List String) := none
  placeHome? : Option (Nat × Nat) := none
  deriving ToJson, FromJson

instance : ToJson Core.Slot where
  toJson s := toJson ({
    toField := s.toField, binding? := s.binding, brand? := s.brand, live := s.live,
    loanFrom? := s.origins.map (·.first), secondView? := s.productRoots?.map Prod.snd,
    otherOrigins := (s.origins.map fun o => match o with
      | .alternatives _ b rest => b :: rest | _ => []).getD [],
    byteSource? := s.byteSource, derivedForget? := s.derivedForget, placeHome? := s.placeHome} : SlotImage)

instance : FromJson Core.Slot where
  fromJson? j := do
    let s : SlotImage ← fromJson? j
    let origins ← match s.loanFrom?, s.secondView?, s.otherOrigins with
      | none, none, [] => pure none
      | some a, some b, [] => pure (some (.product a b))
      | some a, none, rest => pure (some (.choices a rest ()))
      | _, _, _ => throw "inconsistent loan origins in package slot"
    return {toField := s.toField, binding := s.binding?, brand := s.brand?, live := s.live, origins,
            byteSource := s.byteSource?, derivedForget := s.derivedForget?, placeHome := s.placeHome?}


deriving instance ToJson, FromJson for Core.WordTable
deriving instance ToJson, FromJson for Core.ByteLayout

end Vive
