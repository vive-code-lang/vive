-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json.FromToJson
import Vive.Source.Module
import Vive.Core.Check
import Vive.Core.Optimize.Loops.Effects

/-! The compiler cache stores resolved instructions and checked frame facts.
    Reconstruct SSA from the current signature table when a native consumer
    opens a body. Source and editable VIR always go through admission. -/
namespace Vive
open Lean

private def bounded (j : Json) (limit : Nat) : Except String Nat := do
  let n ← j.getNat?
  unless n < limit do throw "integer outside its encoded width"
  return n

private instance : ToJson UInt8 := ⟨fun n => toJson n.toNat⟩
private instance : FromJson UInt8 := ⟨fun j => Nat.toUInt8 <$> bounded j 256⟩
private instance : ToJson UInt32 := ⟨fun n => toJson n.toNat⟩
private instance : FromJson UInt32 := ⟨fun j => Nat.toUInt32 <$> bounded j (2^32)⟩
private instance : ToJson (Fin n) := ⟨fun v => toJson v.val⟩
private instance : FromJson (Fin n) := ⟨fun j => do
  let v ← j.getNat?
  if h : v < n then return ⟨v,h⟩ else throw "index outside its encoded width"⟩

deriving instance ToJson, FromJson for Protocol.Kind
deriving instance ToJson, FromJson for Protocol.Value
deriving instance ToJson, FromJson for Channel.Side
deriving instance ToJson, FromJson for Channel.Rights
deriving instance ToJson, FromJson for Channel.Op
deriving instance ToJson, FromJson for AtomicLibrary.Ty
deriving instance ToJson, FromJson for AtomicLibrary.Op
deriving instance ToJson, FromJson for Interface.Settlement.Phase
deriving instance ToJson, FromJson for Interface.Settlement.Action
deriving instance ToJson, FromJson for Interface.Settlement.Outcome
deriving instance ToJson, FromJson for ProtocolLibrary.Ty
deriving instance ToJson, FromJson for ProtocolLibrary.Op

deriving instance ToJson, FromJson for HostView.Element
deriving instance ToJson, FromJson for HostView.Kind
deriving instance ToJson, FromJson for HostView.Operation
deriving instance ToJson, FromJson for IEEE.Precision
deriving instance ToJson, FromJson for IEEE.Binary
deriving instance ToJson, FromJson for BitEnd
deriving instance ToJson, FromJson for Std.Library
deriving instance ToJson, FromJson for Std.ProtocolOp

deriving instance ToJson, FromJson for Core.IR.Arg
deriving instance ToJson, FromJson for Core.IR.Cmp
deriving instance ToJson, FromJson for Core.IR.WordWidth
deriving instance ToJson, FromJson for Core.IR.Bin
deriving instance ToJson, FromJson for Memory.Span
deriving instance ToJson, FromJson for Memory.Mode
deriving instance ToJson, FromJson for Memory.Loan
deriving instance ToJson, FromJson for Memory.Action
deriving instance ToJson, FromJson for Memory.Instr
deriving instance ToJson, FromJson for Memory.Program
deriving instance ToJson, FromJson for Core.IR.BankOp
deriving instance ToJson, FromJson for Core.IR.Instruction
deriving instance ToJson, FromJson for Core.IR.FieldIdentity
deriving instance ToJson, FromJson for Core.IR.Grants
deriving instance ToJson, FromJson for Core.IR.GrantSide
deriving instance ToJson, FromJson for Core.IR.GrantCut
deriving instance ToJson, FromJson for Core.IR.CapabilityFrame

deriving instance ToJson, FromJson for Core.Assembly.Arch
deriving instance ToJson, FromJson for Core.Assembly.Register
deriving instance ToJson, FromJson for Core.Assembly.CpuBit
deriving instance ToJson, FromJson for Core.Assembly.Feature
deriving instance ToJson, FromJson for Core.Assembly.Variant

deriving instance ToJson, FromJson for Core.Ty
deriving instance ToJson, FromJson for Core.Field
deriving instance ToJson, FromJson for Core.HostOwnedBinding
deriving instance ToJson, FromJson for Core.ValueUse
deriving instance ToJson, FromJson for Core.Record
deriving instance ToJson, FromJson for Core.ByteLiteral
deriving instance ToJson, FromJson for Core.ByteSource
deriving instance ToJson, FromJson for Core.FormalBinding
deriving instance ToJson, FromJson for Core.Slot
deriving instance ToJson, FromJson for Core.WordTable
deriving instance ToJson, FromJson for Core.Line
deriving instance ToJson, FromJson for Core.TableSpec
deriving instance ToJson, FromJson for Core.ByteLayout
deriving instance ToJson, FromJson for Core.MapCapture
deriving instance ToJson, FromJson for Core.MapSpec
deriving instance ToJson, FromJson for Core.ForeignMode
deriving instance ToJson, FromJson for Core.ChildWindow
deriving instance ToJson, FromJson for Core.AmbientF32
deriving instance ToJson, FromJson for Core.LinkedWorker
deriving instance ToJson, FromJson for Core.LinkedCall
deriving instance ToJson, FromJson for Core.NativeLeaf
deriving instance ToJson, FromJson for Core.Proc
deriving instance ToJson, FromJson for Core.SliceInterface
deriving instance ToJson, FromJson for Core.MethodBinding
deriving instance ToJson for Core.ProcedureBindings

instance : FromJson Core.ProcedureBindings where
  fromJson? j := do
    return {
      hasDefault := ← j.getObjValAs? _ "hasDefault"
      targets := ← j.getObjValAs? _ "targets"
      receivers := (← j.getObjValAs? (Option _) "receivers").getD [] }
deriving instance ToJson, FromJson for Core.Program

deriving instance ToJson, FromJson for Core.PlacePath
deriving instance ToJson, FromJson for Core.CallRange
deriving instance ToJson, FromJson for Core.RefRelation
deriving instance ToJson, FromJson for Core.ScalarOp
deriving instance ToJson, FromJson for Core.Operation
deriving instance ToJson, FromJson for Core.ResidentCall

deriving instance ToJson, FromJson for Core.Requirements.Property
deriving instance ToJson, FromJson for Core.Requirements.Application
deriving instance ToJson, FromJson for Core.Requirements.Predicate
deriving instance ToJson, FromJson for Core.Requirements.Origin
deriving instance ToJson, FromJson for Core.Requirements.Use

deriving instance ToJson, FromJson for Source.Formal
deriving instance ToJson, FromJson for Source.Field
deriving instance ToJson, FromJson for Source.Exit
deriving instance ToJson, FromJson for Source.Signature
deriving instance ToJson, FromJson for Source.Line
deriving instance ToJson, FromJson for Source.Procedure
deriving instance ToJson, FromJson for Source.Declaration
deriving instance ToJson, FromJson for Source.Module
deriving instance ToJson for Core.Admission.Inputs
deriving instance ToJson, FromJson for Core.Loops.Footprint
deriving instance ToJson, FromJson for Core.Loops.ExactRead
deriving instance ToJson, FromJson for Core.Loops.CallSummary

namespace Compiler.Package
open Core

structure Body where
  decl : Proc
  code : Array Instr
  unwind : Array (List Nat)
  occupied : Array Nat
  forgets : List (Nat × Ty)
  deriving ToJson, FromJson

def Body.pack (p : CheckedProc) : Body :=
  ⟨p.decl, p.code, p.unwind, p.occupied, p.implicitForgets⟩

def Body.open (b : Body) (signatures : SSA.Signatures) : CheckedProc :=
  {CheckedProc.ofCode b.decl b.code b.unwind b.occupied signatures with implicitForgets := b.forgets}

end Compiler.Package
end Vive
