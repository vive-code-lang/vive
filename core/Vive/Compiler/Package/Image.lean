-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build
import Vive.Compiler.Package.Codec
import Vive.Compiler.Package.MaskDeltas
import Vive.Core.Check
import Vive.Core.Optimize.EffectSummary

/-! The compiler cache stores resolved instructions and checked frame facts.
    Reconstruct SSA from the current signature table when a native consumer
    opens a body. Source and editable VIR always go through admission. -/
namespace Vive
open Lean

deriving instance ToJson, FromJson for Core.Requirements.Property
deriving instance ToJson, FromJson for Core.Requirements.Application
deriving instance ToJson, FromJson for Core.Requirements.Predicate
deriving instance ToJson, FromJson for Core.Requirements.Origin
deriving instance ToJson, FromJson for Core.Requirements.Use

deriving instance ToJson for Core.Admission.Inputs
deriving instance ToJson, FromJson for Core.Footprint
deriving instance ToJson, FromJson for Core.AccessPayload
deriving instance ToJson, FromJson for Core.ExactAccess
deriving instance ToJson, FromJson for Core.ReturnBounds.Fact
deriving instance ToJson, FromJson for Core.ReturnBounds.Summary
deriving instance ToJson, FromJson for Core.LoanSplit
deriving instance ToJson, FromJson for Core.EarlySuccess
deriving instance ToJson, FromJson for Core.CallSummary

namespace Compiler.Package
open Core

structure Body where
  decl : Proc
  code : Array Instr
  unwind : Array (List Nat)
  occupied : FrameMasks
  forgets : List (Nat × Ty)
  excludesExplicitFault : Bool := false
  deriving ToJson, FromJson

def Body.pack (p : CheckedProc) : Body :=
  ⟨p.decl, p.code, p.unwind, p.occupied, p.implicitForgets, p.excludesExplicitFault⟩

def Body.open (b : Body) (signatures : SSA.Signatures) : CheckedProc :=
  {CheckedProc.ofCode b.decl b.code b.unwind b.occupied signatures with
    implicitForgets := b.forgets, excludesExplicitFault := b.excludesExplicitFault}

end Compiler.Package
end Vive
