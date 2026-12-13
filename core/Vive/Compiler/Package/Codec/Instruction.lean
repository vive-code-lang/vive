-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Codec.Frame
import Vive.Compiler.Package.Codec.Value
import Vive.Core.IR.Operation

/-! Package transport for resolved instructions and their operands. -/
namespace Vive
open Lean
open scoped Compiler.Package.TreeCodec Compiler.Package.WordCodec

deriving instance ToJson, FromJson for Channel.Op
deriving instance ToJson, FromJson for AtomicLibrary.Op
deriving instance ToJson, FromJson for Interface.Settlement.Action
deriving instance ToJson, FromJson for Interface.Settlement.Outcome
deriving instance ToJson, FromJson for ProtocolLibrary.Op
deriving instance ToJson, FromJson for HostView.Operation
deriving instance ToJson, FromJson for BitEnd
deriving instance ToJson, FromJson for Std.ProtocolOp

deriving instance ToJson, FromJson for Core.IR.Arg
deriving instance ToJson, FromJson for Core.IR.Cmp
deriving instance ToJson, FromJson for Core.IR.LaneOp
deriving instance ToJson, FromJson for Core.IR.LaneWidth
deriving instance ToJson, FromJson for Core.IR.Bin
deriving instance ToJson, FromJson for Core.IR.BankOp
deriving instance ToJson, FromJson for Core.IR.Instruction
deriving instance ToJson, FromJson for Core.IntLiteral
deriving instance ToJson, FromJson for Core.IntFn, Core.FloatFn, Core.OpenFn
deriving instance ToJson, FromJson for Core.IntOp

deriving instance ToJson, FromJson for Core.PlacePath
deriving instance ToJson, FromJson for Core.CallRange
deriving instance ToJson, FromJson for Core.RefRelation
deriving instance ToJson, FromJson for Core.ScalarOp
deriving instance ToJson, FromJson for Core.WindowSeries
deriving instance ToJson, FromJson for Core.WindowBorrow
deriving instance ToJson, FromJson for Core.ObjectShape.Layout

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

deriving instance ToJson, FromJson for Core.ObjectOp
deriving instance ToJson, FromJson for Core.DestinationOp
deriving instance ToJson, FromJson for Core.Operation
deriving instance ToJson, FromJson for Core.ResidentCall

-- Stored bodies and admission keys encode the same physical instructions.
-- Reuse the generic operation dispatch in both clients.
namespace Compiler.Package.InstructionCodec

@[noinline, nospecialize] scoped instance [ToJson S] [ToJson W] : ToJson (Core.Operation S W) :=
  inferInstance

@[noinline, nospecialize] scoped instance [FromJson S] [FromJson W] : FromJson (Core.Operation S W) :=
  inferInstance

end Compiler.Package.InstructionCodec
end Vive
