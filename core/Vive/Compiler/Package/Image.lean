-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build
import Vive.Compiler.Package.Codec
import Vive.Compiler.Package.MaskDeltas
import Vive.Core.Requirements.Graph
import Vive.Core.Optimize.CallSummary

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

structure Member where
  signature : Proc
  withoutRefusal : Bool
  body : Option Body
  abi : LinkedWorker
  effects : Option CallSummary
  retained : List Nat
  requirements : List Requirements.Use
  calls : List String
  mayFault : Bool
  workerSafe : Bool
  deriving ToJson, FromJson, Inhabited

/-- The identifier installed by `imported`, using the retained body when present. -/
def Member.workerName (m : Member) : String :=
  m.body.elim m.signature.name (·.decl.name)

structure Unit where
  headers : List Source.Module
  slices : List SliceInterface
  members : List Member
  methods : MethodTable
  residents : List (String × ResidentCall)
  records : List Record
  deriving ToJson, FromJson

/-- Callers depend on positional formals. Source origins and local binder spellings
    still belong to the checked definition and its diagnostics. -/
def clientSignature (d : Proc) : Proc := Id.run do
  let some origin := d.linkageOrigin | return d
  if !d.childWindows.isEmpty || (d.nativeLeaf.isSome && !(d.nativeLeaf matches some (.linked _))) then return d
  let names := Std.HashMap.ofList (d.args.zipIdx.map fun (s,i) => (s.name,toString i))
  let rename := fun n => names.getD n n
  let args := d.args.map fun s => {s with
    name := rename s.name, location := none, origins := s.origins.map (·.map rename)
    binding := s.binding.map fun
      | .value n => .value (rename n) | .edit n => .edit (rename n) | .result n => .result (rename n)}
  return {d with
    origin, location := origin, sourceSlots := [], args, yes := d.yes.map rename, no := d.no.map rename
    valueInputs := d.valueInputs.map rename, stagedResults := d.stagedResults.map rename}

end Compiler.Package
end Vive
