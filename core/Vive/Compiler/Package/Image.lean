-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Unit
import Vive.Compiler.Package.Codec
import Vive.Compiler.Package.MaskDeltas

/-! Package transport for checked bodies, summaries and source headers. -/
namespace Vive
open Lean
open scoped Compiler.Package.TreeCodec Compiler.Package.InstructionCodec

deriving instance ToJson, FromJson for Core.Requirements.Property, Core.Requirements.IntegerLimit,
  Core.ProcInstance, Core.Requirements.Predicate, Core.Requirements.Origin, Core.Requirements.Use

deriving instance ToJson, FromJson for Core.Footprint, Core.AccessPayload, Core.ExactAccess,
  Core.ReturnBounds.Fact, Core.ReturnBounds.Summary, Core.LoanSplit, Core.EarlySuccess, Core.CallSummary

namespace Compiler.Package

/-- Store a word per site for small frames and only the changes for wide ones. -/
instance : ToJson FrameMasks where
  toJson masks :=
    let rows : Array Nat := masks
    if rows.all (· < UInt64.size) then toJson rows
    else Json.mkObj [("xor64", toJson (MaskDeltas.encode rows))]

instance : FromJson FrameMasks where
  fromJson?
    | .arr xs => fromJson? (α := Array Nat) (.arr xs)
    | j => MaskDeltas.decode <$> j.getObjValAs? (Array MaskDeltas.Change) "xor64"

deriving instance ToJson, FromJson for SavedFrame, Body, Member, Unit

end Compiler.Package
end Vive
