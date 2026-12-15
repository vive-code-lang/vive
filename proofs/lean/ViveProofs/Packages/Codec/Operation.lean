-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Codec.Instruction
import ViveProofs.Packages.Codec.Tree
import ViveProofs.Packages.Codec.Worker
import ViveProofs.Packages.Codec.Normalize

namespace ViveProofs.Packages.Codec
open Lean (fromJson? toJson)
open Vive.Core
open scoped Vive.Compiler.Package.WordCodec

variant_codec Vive.BitEnd
variant_codec Vive.Channel.Side
variant_codec Vive.Channel.Op
variant_codec Vive.AtomicLibrary.Op
variant_codec Vive.Interface.Settlement.Action
variant_codec Vive.Interface.Settlement.Outcome
variant_codec Vive.ProtocolLibrary.Op
variant_codec Vive.HostView.Element
instance : Roundtrip Vive.HostView.Kind := ⟨host⟩

variant_codec IR.Arg
payload_codec IR.Arg
variant_codec IR.Cmp
variant_codec IR.LaneOp
variant_codec IR.LaneWidth
variant_codec IR.Bin
record_codec IntRep
instance : Roundtrip IntDomain := ⟨domain⟩
variant_codec IntFn
variant_codec FloatFn
variant_codec OpenFn
record_codec IntOp
variant_codec RefRelation
record_codec PlacePath
record_codec ObjectShape.Layout
record_codec ObjectShape.Projection

instance : Roundtrip LoanExtent where
  restored
    | .slice => rfl
    | .place shape => by
      change LoanExtent.place <$> fromJson? (toJson shape) = .ok (.place shape)
      rw [Roundtrip.restored shape]
      rfl
    | .buffer shape => by
      change LoanExtent.buffer <$> fromJson? (toJson shape) = .ok (.buffer shape)
      rw [Roundtrip.restored shape]
      rfl
    | .fixed n (some shape) => by
      change (do
        let (count,elem) ← fromJson? (α := Nat × ObjectShape) (toJson (n,shape))
        return LoanExtent.fixed count (some elem)) = .ok (.fixed n (some shape))
      rw [Roundtrip.restored (n,shape)]
      rfl
    | .fixed n none => by
      change (LoanExtent.fixed · none) <$> fromJson? (toJson n) = .ok (.fixed n none)
      rw [Roundtrip.restored n]
      rfl

instance : Roundtrip ObjectShape.Opening where
  restored o := by
    obtain ⟨layout,mode⟩ := o
    have same : (do return ObjectShape.Opening.mk (← fromJson? (toJson layout)) mode) =
        (.ok ⟨layout,mode⟩ : Result ObjectShape.Opening) := by
      rw [Roundtrip.restored]; rfl
    cases mode <;> exact same

variable {α β : Type} [Lean.ToJson α] [Lean.ToJson β] [Lean.FromJson α] [Lean.FromJson β] [Roundtrip α] [Roundtrip β]
variant_codec (OpenArg α)
variant_codec (Vive.Std.ProtocolOp α)
variant_codec (Vive.HostView.Operation α β)
variant_codec (IR.BankOp α β)
record_codec (CallRange β)
record_codec (WindowSeries β)
payload_codec (WindowSeries β)
attribute [local simp] lookup_optional optional_default List.lookup_append
record_codec (WindowBorrow α β)
variant_codec (ObjectOp α β)
variant_codec (DestinationOp α β)
variant_codec (ScalarOp α β)
variant_codec (IR.Instruction α)

-- The absent first index of a fill uses JSON null. Every IR.Arg is a payload.
variable [Payload β]

set_option maxHeartbeats 2400000 in
variant_codec (Operation α β)

theorem instruction_roundtrip (i : Instr) : fromJson? (toJson i) = .ok i := Roundtrip.restored i

end ViveProofs.Packages.Codec
