-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Codec.Frame
import Vive.Compiler.Package.Codec.Provider
import Vive.Core.IR.Declarations

/-! Package transport for physical procedure declarations and their entry contracts. -/
namespace Vive
open Lean
open scoped Compiler.Package.TreeCodec Compiler.Package.WordCodec

deriving instance ToJson, FromJson for Core.Effects.Permit
deriving instance ToJson, FromJson for Core.Effects.Policy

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
deriving instance ToJson, FromJson for Core.ChildWindow
deriving instance ToJson, FromJson for Core.InterfaceImpl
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
