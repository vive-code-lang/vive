-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Widths
import ViveProofs.Packages.Codec.Variants
import ViveProofs.Packages.Codec.Normalize

namespace ViveProofs.Packages.Codec
open Lean (fromJson? toJson Json)
open Vive.Core
open scoped Vive.Compiler.Package.WordCodec

record_codec ByteLiteral
variant_codec ByteSource
payload_codec ByteSource
variant_codec FormalBinding
payload_codec FormalBinding
record_codec IR.FieldIdentity
payload_codec IR.FieldIdentity

theorem slot_roundtrip (x : Slot) : fromJson? (toJson x) = .ok x := by
  conv =>
    lhs
    unpack_fields
    arg 1
    unpack_fields
  simp [field, Roundtrip.restored, read_optional, List.lookup_cons, List.lookup_append,
    lookup_optional, optional_default, Except.mapError, Except.bind, bind, pure, Except.pure]
  obtain ⟨slot,binding,brand,live,origins,source,duties,home⟩ := x
  cases origins
  · rfl
  · rename_i root; cases root <;> rfl

instance : Roundtrip Slot := ⟨slot_roundtrip⟩

record_codec IR.InterfaceMember
payload_codec IR.InterfaceMember

record_codec Vive.Channel.Rights
variant_codec Vive.Protocol.Kind
variant_codec Vive.Protocol.Value
variant_codec Vive.AtomicLibrary.Ty
payload_codec Vive.AtomicLibrary.Ty
variant_codec Vive.Interface.Settlement.Phase
variant_codec Vive.ProtocolLibrary.Ty
payload_codec Vive.ProtocolLibrary.Ty

record_codec IR.Grants
variant_codec IR.GrantSide
record_codec IR.GrantCut
payload_codec IR.GrantCut
record_codec IR.CapabilityFrame
variant_codec IR.WordWidth
payload_codec IR.WordWidth

record_codec Effects.Permit
variant_codec Effects.Policy
variant_codec Effects.Wait
record_codec Effects.Provider
payload_codec Effects.Provider
variant_codec Effects.Identity
record_codec Effects.Event
variant_codec Effects.Node
record_codec Effects.Flow
payload_codec Effects.Flow

record_codec WordTable
payload_codec WordTable
record_codec TableSpec
payload_codec TableSpec
variant_codec ByteLayout
payload_codec ByteLayout
variant_codec MapCapture
payload_codec MapCapture
record_codec MapSpec
payload_codec MapSpec
variant_codec ForeignMode
record_codec ChildWindow
variant_codec Vive.Std.Library
record_codec LinkedWorker
payload_codec LinkedWorker
record_codec LinkedCall

variant_codec Assembly.Arch
variant_codec Assembly.Register
record_codec Assembly.CpuBit
payload_codec Assembly.CpuBit
instance : Roundtrip Assembly.Feature where
  restored f := by
    cases f with
    | cpu | hwcap => rfl
    | compiler name probe =>
      change (do let p ← fromJson? (toJson probe); return Assembly.Feature.compiler name p) = _
      rw [Roundtrip.restored]; rfl
instance : Roundtrip Assembly.Variant where
  restored x := by
    obtain ⟨a,fs,words,regs,text⟩ := x
    have fields (inputs : List String) : (do
      let memoryInputs ← fromJson? (toJson inputs)
      let instructions ← fromJson? (toJson text)
      let arch ← fromJson? (toJson a)
      let features ← fromJson? (toJson fs)
      let clobbers ← fromJson? (toJson regs)
      pure ({arch,features,memoryInputs,clobbers,instructions} : Assembly.Variant)) =
        Except.ok ⟨a,fs,inputs,regs,text⟩ := by
      simp [Roundtrip.restored,bind,Except.bind,pure,Except.pure]
    cases words with
    | nil => exact fields []
    | cons h t => exact fields (h::t)

end ViveProofs.Packages.Codec
