-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Compiler.Package.Codec.Value
import Vive.Core.IR.Operation
import Vive.Source.Syntax

/-! Package encoding for source declarations and resolved instructions. -/
namespace Vive
open Lean

open scoped Compiler.Package.WordCodec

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

deriving instance ToJson, FromJson for HostView.Operation
deriving instance ToJson, FromJson for BitEnd
deriving instance ToJson, FromJson for Std.Library
deriving instance ToJson, FromJson for Std.ProtocolOp

deriving instance ToJson, FromJson for Core.IR.Arg
deriving instance ToJson, FromJson for Core.IR.Cmp
deriving instance ToJson, FromJson for Core.IR.LaneOp
deriving instance ToJson, FromJson for Core.IR.LaneWidth
deriving instance ToJson, FromJson for Core.IR.Bin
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

-- Runtime selectors have their own keys so older readers cannot
-- mistake them for compiler guards.
instance : ToJson Core.Assembly.Feature where
  toJson
    | .compiler name probe => Json.mkObj [("macroName",toJson name),("probe",toJson probe)]
    | .cpu name => Json.mkObj [("cpu",toJson name)]
    | .hwcap name flag ext => Json.mkObj [("hwcap",Json.mkObj
        [("macroName",toJson name),("flag",toJson flag),("extension",toJson ext)])]

instance : FromJson Core.Assembly.Feature where
  fromJson? j := do
    if let .ok cpu := j.getObjVal? "cpu" then return .cpu (← cpu.getStr?)
    if let .ok cap := j.getObjVal? "hwcap" then
      return .hwcap (← cap.getObjValAs? _ "macroName") (← cap.getObjValAs? _ "flag") (← cap.getObjValAs? _ "extension")
    return .compiler (← j.getObjValAs? _ "macroName") (← j.getObjValAs? _ "probe")

deriving instance ToJson, FromJson for Core.Assembly.InputMode

-- A constrained template carries the operand locations with its text.
-- A plain instruction array denotes register inputs.
instance : ToJson Core.Assembly.Variant where
  toJson v :=
    let text := toJson v.instructions
    let modes := v.inputModes
    let body := if modes.isEmpty then text
      else if modes.all (·.2 == .rm) then Json.mkObj [("rm",toJson (modes.map Prod.fst)),("text",text)]
      else Json.mkObj [("inputs",toJson modes),("text",text)]
    Json.mkObj [("arch",toJson v.arch),("features",toJson v.features),("clobbers",toJson v.clobbers),("instructions",body)]

instance : FromJson Core.Assembly.Variant where
  fromJson? j := do
    let body ← j.getObjVal? "instructions"
    let (inputModes,instructions) ← if let .arr _ := body then pure ([],← fromJson? body)
      else if let .ok modes := body.getObjVal? "inputs" then pure (← fromJson? modes,← body.getObjValAs? _ "text")
      else
        let words ← body.getObjValAs? (List String) "rm"
        pure (words.map (·,Core.Assembly.InputMode.rm),← body.getObjValAs? _ "text")
    let arch ← j.getObjValAs? Core.Assembly.Arch "arch"
    let features ← j.getObjValAs? (List Core.Assembly.Feature) "features"
    let clobbers ← j.getObjValAs? (List String) "clobbers"
    return {arch,features,clobbers,inputModes,instructions}

deriving instance ToJson, FromJson for Core.IntFn
deriving instance ToJson, FromJson for Core.IntOp
deriving instance ToJson, FromJson for Core.Field
deriving instance ToJson, FromJson for Core.HostOwnedBinding
deriving instance ToJson, FromJson for Core.ValueUse
deriving instance ToJson, FromJson for Core.StorageAllocator
-- A Boolean denotes the original live or vacant method slot.
instance : ToJson Core.MethodMode where
  toJson
    | .input => .bool true
    | .output => .bool false
    | .edit => .str "edit"

instance : FromJson Core.MethodMode where
  fromJson?
    | .bool true => .ok .input
    | .bool false => .ok .output
    | .str "edit" => .ok .edit
    | _ => .error "expected a method slot mode"

deriving instance ToJson, FromJson for Core.Record
deriving instance ToJson, FromJson for Core.ByteLiteral
deriving instance ToJson, FromJson for Core.ByteSource
deriving instance ToJson, FromJson for Core.FormalBinding
/-- Package interfaces encode ordered roles separately from alternative
    parents. Keep the on-disk layout stable across compiler installations. -/
private structure SlotImage extends Core.Field where
  binding? : Option Core.FormalBinding := none
  brand? : Option Core.IR.FieldIdentity := none
  live : Bool := false
  loanFrom? : Option String := none
  otherOrigins : List String := []
  secondView? : Option String := none
  byteSource? : Option Core.ByteSource := none
  derivedForget? : Option (List String) := none
  placeHome? : Option (Nat × Nat) := none
  deriving ToJson, FromJson

instance : ToJson Core.Slot where
  toJson s := toJson ({
    toField := s.toField, binding? := s.binding, brand? := s.brand, live := s.live,
    loanFrom? := s.origins.map (·.first), secondView? := s.productRoots?.map Prod.snd,
    otherOrigins := (s.origins.map fun o => match o with
      | .alternatives _ b rest => b :: rest | _ => []).getD [],
    byteSource? := s.byteSource, derivedForget? := s.derivedForget, placeHome? := s.placeHome} : SlotImage)

instance : FromJson Core.Slot where
  fromJson? j := do
    let s : SlotImage ← fromJson? j
    let origins ← match s.loanFrom?, s.secondView?, s.otherOrigins with
      | none, none, [] => pure none
      | some a, some b, [] => pure (some (.product a b))
      | some a, none, rest => pure (some (.choices a rest ()))
      | _, _, _ => throw "inconsistent loan origins in package slot"
    return {toField := s.toField, binding := s.binding?, brand := s.brand?, live := s.live, origins,
            byteSource := s.byteSource?, derivedForget := s.derivedForget?, placeHome := s.placeHome?}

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
    Json.opt "issuedIn" x.issuedIn ++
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
      issuedIn := ← j.getObjValAs? _ "issuedIn",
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
deriving instance ToJson, FromJson for Core.CastEvaluation
deriving instance ToJson, FromJson for Core.ExpressionPolicy
deriving instance ToJson, FromJson for Core.AmbientOp
deriving instance ToJson, FromJson for Core.LinkedWorker
deriving instance ToJson, FromJson for Core.LinkedCall

-- The object carries the physical declaration. An explicit pair preserves a
-- field loan even when its words spell an intrinsic operation.
instance : ToJson Core.RegionOp where
  toJson op :=
    let (address,extent) := op.fields
    if (op matches .lend ..) && !(Core.RegionOp.ofFields address extent matches .lend ..) then
      toJson (address,extent)
    else Json.mkObj [("address",toJson address),("extent",toJson extent)]

instance : FromJson Core.RegionOp where
  fromJson? j := do
    if let .arr _ := j then
      let (address,extent) ← fromJson? (α := String × String) j
      return .lend address extent
    return .ofFields (← j.getObjValAs? _ "address") (← j.getObjValAs? _ "extent")

deriving instance ToJson, FromJson for Core.NativeLeaf
deriving instance ToJson, FromJson for Core.IR.InterfaceMember
deriving instance ToJson, FromJson for Core.InterfaceImpl
deriving instance ToJson, FromJson for Core.Foreign.CType
deriving instance ToJson, FromJson for Core.Foreign.CInput
deriving instance ToJson, FromJson for Core.Foreign.CResult
deriving instance ToJson, FromJson for Core.Foreign.CCall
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

deriving instance ToJson, FromJson for Source.SlotMode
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
instance : ToJson Source.ArithmeticMode := ⟨fun mode => toJson mode.text⟩
instance : FromJson Source.ArithmeticMode where
  fromJson? j := do
    let text ← j.getStr?
    let some mode := Source.ArithmeticMode.parse? (text.splitOn " ")
      | throw s!"unknown arithmetic mode {text}"
    return mode
deriving instance ToJson, FromJson for Source.Procedure
deriving instance ToJson, FromJson for Source.Declaration
deriving instance ToJson, FromJson for Source.Module

end Vive
