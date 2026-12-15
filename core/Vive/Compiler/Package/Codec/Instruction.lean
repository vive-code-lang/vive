-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Codec.Frame
import Vive.Compiler.Package.Codec.Value
import Vive.Core.IR.Operation

/-! Package transport for resolved instructions and their operands. -/
namespace Vive
open Lean
open scoped Compiler.Package.TreeCodec Compiler.Package.WordCodec

deriving instance ToJson, FromJson for Channel.Op, AtomicLibrary.Op, Interface.Settlement.Action,
  Interface.Settlement.Outcome, ProtocolLibrary.Op, HostView.Operation, BitEnd, Std.ProtocolOp

deriving instance ToJson, FromJson for Core.IR.Arg, Core.IR.Cmp, Core.IR.LaneOp, Core.IR.LaneWidth,
  Core.IR.Bin, Core.IR.BankOp, Core.IR.Instruction, Core.OpenArg, Core.IntFn, Core.FloatFn, Core.OpenFn,
  Core.IntOp

deriving instance ToJson, FromJson for Core.PlacePath, Core.CallRange, Core.RefRelation, Core.ScalarOp,
  Core.WindowSeries, Core.WindowBorrow, Core.ObjectShape.Layout

-- A plain layout describes an offset in bytes. Tag a row offset so that
-- a reader cannot interpret it as a byte offset.
instance : ToJson Core.ObjectShape.Opening where
  toJson o :=
    let l := toJson o.layout
    match o.mode with
    | .fromBytes => l
    | .same => Json.mkObj [("elements",l)]
    | .toBytes => Json.mkObj [("toBytes",l)]

instance : FromJson Core.ObjectShape.Opening where
  fromJson? j := do
    match j.getObjVal? "elements" with
    | .ok l => return ⟨← fromJson? l, .same⟩
    | .error _ =>
      match j.getObjVal? "toBytes" with
      | .ok l => return ⟨← fromJson? l, .toBytes⟩
      | .error _ => return ⟨← fromJson? j, .fromBytes⟩

deriving instance ToJson, FromJson for Core.ObjectShape.Projection

-- Scalar arrays need only a count. Inline products retain their resolved shape.
instance : ToJson Core.LoanExtent where
  toJson
    | .fixed n none => toJson n
    | .fixed n (some shape) => .mkObj [("fixed",toJson (n,shape))]
    | .slice => .str "slice"
    | .place shape => .mkObj [("place",toJson shape)]
    | .buffer shape => .mkObj [("buffer",toJson shape)]

instance : FromJson Core.LoanExtent where
  fromJson?
    | .str "slice" => pure .slice
    | j@(.obj _) =>
      if (j.getObjVal? "fixed").isOk then do
        let (n,shape) ← j.getObjValAs? (Nat × Core.ObjectShape) "fixed"
        return .fixed n (some shape)
      else if (j.getObjVal? "place").isOk then Core.LoanExtent.place <$> j.getObjValAs? Core.ObjectShape "place"
      else Core.LoanExtent.buffer <$> j.getObjValAs? Core.ObjectShape "buffer"
    | j => (Core.LoanExtent.fixed · none) <$> fromJson? j

deriving instance ToJson, FromJson for Core.ObjectOp, Core.DestinationOp, Core.Operation, Core.ResidentCall

-- Stored bodies and admission keys encode the same physical instructions.
-- Reuse the generic operation dispatch in both clients.
namespace Compiler.Package.InstructionCodec

@[noinline, nospecialize] scoped instance [ToJson S] [ToJson W] : ToJson (Core.Operation S W) :=
  inferInstance

@[noinline, nospecialize] scoped instance [FromJson S] [FromJson W] : FromJson (Core.Operation S W) :=
  inferInstance

end Compiler.Package.InstructionCodec
end Vive
