-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Tables
import Vive.Core.IR.Declarations
import Vive.Source.Syntax
import Vive.Core.Requirements.Uses
import Vive.Core.Optimize.CallSummary

/-! Resolved instructions, public summaries and checked frame facts in a
    compiled package. Source and editable VIR always go through admission. -/
namespace Vive.Compiler.Package
open Core

/-- One occupancy mask per instruction in the checked frame. -/
def FrameMasks := Array Nat
  deriving Inhabited, DecidableEq

/-- The cache and an archived body carry the same checked frame facts. -/
structure SavedFrame where
  unwind : Array (List Nat)
  occupied : FrameMasks
  forgets : List (Nat × Ty)
  deriving Inhabited, DecidableEq

structure Body extends SavedFrame where
  decl : Proc
  code : Array Instr

structure Member where
  signature : Proc
  withoutRefusal : Bool
  body : Option Body
  abi : LinkedWorker
  effects : Option CallSummary
  retained : List Nat
  requirements : List Requirements.Use
  calls : List String
  /-- Type arguments in reachable checked calls, including closed defaults. -/
  callTypes? : Option (List (List Ty)) := none
  /-- Public method applications already replaced at their checked call sites. -/
  methodSites? : Option (List (Nat × String × List Ty)) := none
  /-- Checked resident or value hooks. Local slots are absent from archived signatures. -/
  storage : List (String × Bool)
  /-- Present when the application determines storage. Only shapes absent
      from the argument frame need to travel with the worker. -/
  storageTypes? : Option (List Ty) := none
  mayFault : Bool
  workerSafe : Bool
  deriving Inhabited

def Member.requirementsByName (members : List Member) : Std.HashMap String (List Requirements.Use) :=
  Analysis.toMap members fun m => (m.signature.name,m.requirements)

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
  /-- Concrete worker, authored body and its ordered calls when dispatch redirects it. -/
  routes? : Option (List (String × String × List String)) := none
  /-- Applied defaults and forwarded implementations in compiled workers. -/
  choices? : Option (List (ProcInstance × Option ProcInstance)) := none

/-- Complete normalized declarations belonging to the persisted frames. -/
abbrev RecordTerms := List (String × String)

/-- Callers depend on positional formals. Source origins and local binder spellings
    still belong to the checked definition and its diagnostics. -/
def clientSignature (d : Proc) : Proc := Id.run do
  let some origin := d.linkageOrigin | return d
  if !d.childWindows.isEmpty || (d.nativeLeaf.isSome && !(d.nativeLeaf matches some (.linked _))) then return d
  let names := Analysis.Indexed.toMap d.args fun i s => (s.name,toString i)
  let rename := fun n => names.getD n n
  let args := d.args.map fun s => {s with
    name := rename s.name, location := none, origins := s.origins.map (·.map rename)
    binding := s.binding.map fun
      | .value n => .value (rename n) | .edit n => .edit (rename n) | .result n => .result (rename n)}
  return {d with
    origin, location := origin, sourceSlots := [], args, yes := d.yes.map rename, no := d.no.map rename
    takenInputs? := d.takenInputs?.map (·.map rename)
    valueInputs := d.valueInputs.map rename, stagedResults := d.stagedResults.map rename}

end Vive.Compiler.Package
