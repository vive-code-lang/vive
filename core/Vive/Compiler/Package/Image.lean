-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Unit
import Vive.Compiler.Package.Codec
import Vive.Compiler.Package.MaskDeltas

/-! Package transport for checked bodies, summaries and source headers. -/
namespace Vive
open Lean
open scoped Compiler.Package.TreeCodec

deriving instance ToJson, FromJson for Core.Requirements.Property
deriving instance ToJson, FromJson for Core.ProcInstance
deriving instance ToJson, FromJson for Core.Requirements.Predicate
deriving instance ToJson, FromJson for Core.Requirements.Origin
deriving instance ToJson, FromJson for Core.Requirements.Use

deriving instance ToJson, FromJson for Core.Footprint
deriving instance ToJson, FromJson for Core.AccessPayload
deriving instance ToJson, FromJson for Core.ExactAccess
deriving instance ToJson, FromJson for Core.ReturnBounds.Fact
deriving instance ToJson, FromJson for Core.ReturnBounds.Summary
deriving instance ToJson, FromJson for Core.LoanSplit
deriving instance ToJson, FromJson for Core.EarlySuccess
deriving instance ToJson, FromJson for Core.CallSummary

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

deriving instance ToJson, FromJson for SavedFrame

-- A body uses the shared opcode codecs. Specializing them for its physical
-- operands duplicates the entire operation and operand dispatch here.
@[noinline, nospecialize] local instance [ToJson S] [ToJson W] : ToJson (Core.Operation S W) :=
  inferInstance

@[noinline, nospecialize] local instance [FromJson S] [FromJson W] : FromJson (Core.Operation S W) :=
  inferInstance

deriving instance ToJson, FromJson for Body
deriving instance ToJson, FromJson for Member
deriving instance ToJson, FromJson for Unit

end Compiler.Package
end Vive
