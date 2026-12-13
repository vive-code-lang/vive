-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Codec.Frame
import Vive.Compiler.Package.Codec.Value
import Vive.Core.IR.Declarations

/-! Package transport for native leaves, physical procedure declarations and their entry contracts. -/
namespace Vive
open Lean
open scoped Compiler.Package.TreeCodec Compiler.Package.WordCodec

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

deriving instance ToJson, FromJson for Core.Effects.Permit
deriving instance ToJson, FromJson for Core.Effects.Policy
deriving instance ToJson, FromJson for Core.Effects.Wait
deriving instance ToJson, FromJson for Core.Effects.Provider
deriving instance ToJson, FromJson for Core.Effects.Identity
deriving instance ToJson, FromJson for Core.Effects.Event
deriving instance ToJson, FromJson for Core.Effects.Node
deriving instance ToJson, FromJson for Core.Effects.Flow

instance : ToJson Core.Line where
  toJson x := Json.mkObj <|
    (if x.issuers.isEmpty then [] else [("issuers",toJson x.issuers)]) ++
    Json.opt "resolvedCall" x.resolvedCall ++
    Json.opt "literalTable" x.literalTable ++
    Json.opt "grantCut" x.grantCut ++
    Json.opt "effectLimit" x.effectLimit ++
    (if x.requiresSpawn then [("requiresSpawn",toJson true)] else []) ++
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
      requiresSpawn := (← j.getObjValAs? (Option Bool) "requiresSpawn").getD false,
      issuers := (← j.getObjValAs? (Option (Array (Option String))) "issuers").getD #[],
      resolvedCall := ← j.getObjValAs? _ "resolvedCall",
      literalTable := ← j.getObjValAs? _ "literalTable",
      grantCut := ← j.getObjValAs? _ "grantCut",
      isolatedCall := ← j.getObjValAs? _ "isolatedCall",
      effectLimit := ← j.getObjValAs? _ "effectLimit",
      totalFork := ← j.getObjValAs? _ "totalFork",
      tailCall := ← j.getObjValAs? _ "tailCall"}
deriving instance ToJson, FromJson for Core.TableSpec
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
deriving instance ToJson, FromJson for Core.InterfaceImpl
deriving instance ToJson, FromJson for Core.Foreign.CType
deriving instance ToJson, FromJson for Core.Foreign.CInput
deriving instance ToJson, FromJson for Core.Foreign.CResult
deriving instance ToJson, FromJson for Core.Foreign.CCall
deriving instance ToJson, FromJson for Core.TypeBound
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

end Vive
