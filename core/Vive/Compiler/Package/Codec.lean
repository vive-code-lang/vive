-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json.FromToJson
import Vive.Core.IR.Operation
import Vive.Source.Syntax

/-! Package encoding for source declarations and resolved instructions. -/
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
deriving instance ToJson, FromJson for Core.IR.LaneOp
deriving instance ToJson, FromJson for Core.IR.LaneWidth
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

-- CPU requirements have no macroName, so a reader that only understands
-- compiler guards cannot silently omit a required runtime test.
instance : ToJson Core.Assembly.Feature where
  toJson
    | .compiler name probe => Json.mkObj [("macroName",toJson name),("probe",toJson probe)]
    | .cpu name => Json.mkObj [("cpu",toJson name)]

instance : FromJson Core.Assembly.Feature where
  fromJson? j := do
    if let .ok cpu := j.getObjVal? "cpu" then return .cpu (← cpu.getStr?)
    return .compiler (← j.getObjValAs? _ "macroName") (← j.getObjValAs? _ "probe")

deriving instance ToJson, FromJson for Core.Assembly.Variant

deriving instance ToJson, FromJson for Core.IntRep
deriving instance ToJson, FromJson for Core.IntDomain
deriving instance ToJson, FromJson for Core.IntFn
deriving instance ToJson, FromJson for Core.IntOp
deriving instance ToJson, FromJson for Core.Ty
deriving instance ToJson, FromJson for Core.Field
deriving instance ToJson, FromJson for Core.HostOwnedBinding
deriving instance ToJson, FromJson for Core.ValueUse
deriving instance ToJson, FromJson for Core.StorageAllocator
deriving instance ToJson, FromJson for Core.Record
deriving instance ToJson, FromJson for Core.ByteLiteral
deriving instance ToJson, FromJson for Core.ByteSource
deriving instance ToJson, FromJson for Core.FormalBinding
/-- Package interfaces encode ordered roles separately from alternative
    parents. Keep the on-disk layout stable across compiler installations. -/
private structure SlotImage extends Core.Field where
  binding : Option Core.FormalBinding := none
  brand : Option Core.IR.FieldIdentity := none
  live : Bool := false
  loanFrom : Option String := none
  otherOrigins : List String := []
  secondView : Option String := none
  byteSource : Option Core.ByteSource := none
  derivedForget : Option (List String) := none
  placeHome : Option (Nat × Nat) := none
  deriving ToJson, FromJson

instance : ToJson Core.Slot where
  toJson s := toJson ({
    toField := s.toField, binding := s.binding, brand := s.brand, live := s.live,
    loanFrom := s.origins.map (·.first), secondView := s.productRoots?.map Prod.snd,
    otherOrigins := (s.origins.map fun o => match o with
      | .alternatives _ b rest => b :: rest | _ => []).getD [],
    byteSource := s.byteSource, derivedForget := s.derivedForget, placeHome := s.placeHome} : SlotImage)

instance : FromJson Core.Slot where
  fromJson? j := do
    let s : SlotImage ← fromJson? j
    let origins ← match s.loanFrom, s.secondView, s.otherOrigins with
      | none, none, [] => pure none
      | some a, some b, [] => pure (some (.product a b))
      | some a, none, rest => pure (some (.choices a rest ()))
      | _, _, _ => throw "inconsistent loan origins in package slot"
    return {toField := s.toField, binding := s.binding, brand := s.brand, live := s.live, origins,
            byteSource := s.byteSource, derivedForget := s.derivedForget, placeHome := s.placeHome}

deriving instance ToJson, FromJson for Core.Effects.Permit
deriving instance ToJson, FromJson for Core.Effects.Policy
deriving instance ToJson, FromJson for Core.Effects.Wait
deriving instance ToJson, FromJson for Core.Effects.Provider
deriving instance ToJson, FromJson for Core.Effects.Identity
deriving instance ToJson, FromJson for Core.Effects.Event
deriving instance ToJson, FromJson for Core.Effects.Node
deriving instance ToJson, FromJson for Core.Effects.Flow
deriving instance ToJson, FromJson for Core.WordTable
instance : ToJson Core.Line where
  toJson x := Json.mkObj <|
    Json.opt "resolvedCall" x.resolvedCall ++
    Json.opt "literalTable" x.literalTable ++
    Json.opt "grantCut" x.grantCut ++
    Json.opt "effectLimit" x.effectLimit ++
    (if x.keySnapshot then [("keySnapshot",toJson true)] else []) ++
    [("location",toJson x.location), ("words",toJson x.words),
     ("isolatedCall",toJson x.isolatedCall), ("totalFork",toJson x.totalFork),
     ("tailCall",toJson x.tailCall)]

instance : FromJson Core.Line where
  fromJson? j := do
    return {
      location := ← j.getObjValAs? _ "location",
      content := .text (← j.getObjValAs? (List String) "words"),
      keySnapshot := (← j.getObjValAs? (Option Bool) "keySnapshot").getD false,
      resolvedCall := ← j.getObjValAs? _ "resolvedCall",
      literalTable := ← j.getObjValAs? _ "literalTable",
      grantCut := ← j.getObjValAs? _ "grantCut",
      isolatedCall := ← j.getObjValAs? _ "isolatedCall",
      effectLimit := ← j.getObjValAs? _ "effectLimit",
      totalFork := ← j.getObjValAs? _ "totalFork",
      tailCall := ← j.getObjValAs? _ "tailCall"}
deriving instance ToJson, FromJson for Core.TableSpec
deriving instance ToJson, FromJson for Core.ByteLayout
deriving instance ToJson, FromJson for Core.MapCapture
deriving instance ToJson, FromJson for Core.MapSpec
deriving instance ToJson, FromJson for Core.ForeignMode
deriving instance ToJson, FromJson for Core.ChildWindow
deriving instance ToJson, FromJson for IEEE.Comparison
deriving instance ToJson, FromJson for IEEE.Logical
deriving instance ToJson, FromJson for IEEE.InputKind
deriving instance ToJson, FromJson for IEEE.Expression
deriving instance ToJson, FromJson for Core.CastEvaluation
deriving instance ToJson, FromJson for Core.ExpressionPolicy
deriving instance ToJson, FromJson for Core.AmbientOp
deriving instance ToJson, FromJson for Core.LinkedWorker
deriving instance ToJson, FromJson for Core.LinkedCall
deriving instance ToJson, FromJson for Core.NativeLeaf
deriving instance ToJson, FromJson for Core.IR.InterfaceMember
deriving instance ToJson, FromJson for Core.InterfaceImpl
deriving instance ToJson, FromJson for Core.Proc
deriving instance ToJson, FromJson for Core.SliceInterface
deriving instance ToJson, FromJson for Core.MethodBinding
deriving instance ToJson for Core.ProcedureBindings

instance : FromJson Core.ProcedureBindings where
  fromJson? j := do
    return {
      hasDefault := ← j.getObjValAs? _ "hasDefault"
      targets := ← j.getObjValAs? _ "targets"
      families := ← j.getObjValAs? _ "families"
      receivers := (← j.getObjValAs? (Option _) "receivers").getD [] }
deriving instance ToJson, FromJson for Core.Program

deriving instance ToJson, FromJson for Core.PlacePath
deriving instance ToJson, FromJson for Core.CallRange
deriving instance ToJson, FromJson for Core.RefRelation
deriving instance ToJson, FromJson for Core.ScalarOp
deriving instance ToJson, FromJson for Core.WindowSeries
deriving instance ToJson, FromJson for Core.WindowBorrow
deriving instance ToJson, FromJson for Core.ObjectShape
deriving instance ToJson, FromJson for Core.ObjectShape.Layout

-- A plain layout describes an offset in bytes. Tag a row offset so that
-- a reader cannot interpret it as a byte offset.
instance : ToJson Core.ObjectShape.Opening where
  toJson o :=
    let l := toJson o.layout
    if o.byElement then Json.mkObj [("elements",l)] else l

instance : FromJson Core.ObjectShape.Opening where
  fromJson? j := do
    match j.getObjVal? "elements" with
    | .ok l => return ⟨← fromJson? l, true⟩
    | .error _ => return ⟨← fromJson? j, false⟩

deriving instance ToJson, FromJson for Core.ObjectShape.Projection
deriving instance ToJson, FromJson for Core.ObjectOp
deriving instance ToJson, FromJson for Core.DestinationOp
deriving instance ToJson, FromJson for Core.Operation
deriving instance ToJson, FromJson for Core.ResidentCall

deriving instance ToJson, FromJson for Source.Formal
deriving instance ToJson, FromJson for Source.Field
deriving instance ToJson, FromJson for Source.Exit
deriving instance ToJson, FromJson for Source.LogicalCall
deriving instance ToJson, FromJson for Source.Signature
instance : ToJson Source.Line where
  toJson x := Json.mkObj [("number",toJson x.number),
    ("words",toJson x.words),
    ("file",toJson x.file),
    ("column",toJson x.column)]

instance : FromJson Source.Line where
  fromJson? j := do
    return {
      number := ← j.getObjValAs? _ "number",
      content := .text (← j.getObjValAs? (List String) "words"),
      file := ← j.getObjValAs? _ "file",
      column := ← j.getObjValAs? _ "column"}
deriving instance ToJson, FromJson for Source.WordArithmetic
deriving instance ToJson, FromJson for Source.Procedure
deriving instance ToJson, FromJson for Source.Declaration
deriving instance ToJson, FromJson for Source.Module

end Vive
