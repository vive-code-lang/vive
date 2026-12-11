-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build
import Vive.Source.Syntax
import Vive.Core.Requirements.Uses
import Vive.Core.Optimize.CallSummary

/-! The compiler cache stores resolved instructions and checked frame facts.
    Reconstruct SSA from the current signature table when a native consumer
    opens a body. Source and editable VIR always go through admission. -/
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

def SavedFrame.capture (p : CheckedProc) : SavedFrame :=
  ⟨p.unwind, p.occupied, p.implicitForgets⟩

def SavedFrame.open (f : SavedFrame) (decl : Proc) (code : Array Instr) (signatures : SSA.Signatures) : CheckedProc :=
  {CheckedProc.ofCode decl code f.unwind f.occupied signatures with implicitForgets := f.forgets}

structure Body extends SavedFrame where
  decl : Proc
  code : Array Instr
  excludesExplicitFault : Bool := false

def SavedFrame.body (frame : SavedFrame) (p : CheckedProc) : Body :=
  ⟨frame, p.decl, p.code, p.excludesExplicitFault⟩

def Body.pack (p : CheckedProc) : Body := (SavedFrame.capture p).body p

def Body.open (b : Body) (signatures : SSA.Signatures) : CheckedProc :=
  {b.toSavedFrame.open b.decl b.code signatures with excludesExplicitFault := b.excludesExplicitFault}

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
  deriving Inhabited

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

end Vive.Compiler.Package
