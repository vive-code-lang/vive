-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Unit
import Vive.Compiler.Package.Codec

/-! Package transport for checked bodies, summaries and source headers. -/
namespace Vive
open Lean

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

deriving instance ToJson, FromJson for Body
deriving instance ToJson, FromJson for Member
deriving instance ToJson, FromJson for Unit

end Compiler.Package
end Vive
