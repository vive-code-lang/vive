-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Codec.Type
import Vive.Source.Syntax

/-! Package transport for lexical declarations and source modules. -/
namespace Vive.Source
open Lean
open scoped Compiler.Package.TreeCodec

deriving instance ToJson, FromJson for SlotMode
deriving instance ToJson, FromJson for Formal
deriving instance ToJson, FromJson for Field
deriving instance ToJson, FromJson for Exit
private instance : ToJson Transfers := ⟨fun t => toJson t.names⟩
private instance : FromJson Transfers := ⟨fun j => Transfers.ofList <$> fromJson? j⟩
deriving instance ToJson, FromJson for LogicalCall
deriving instance ToJson, FromJson for Signature
instance : ToJson Line where
  toJson x := Json.mkObj [("number",toJson x.number),
    ("words",toJson x.words),
    ("file",toJson x.file),
    ("column",toJson x.column)]

instance : FromJson Line where
  fromJson? j := do
    return {
      number := ← j.getObjValAs? _ "number",
      content := .text (← j.getObjValAs? (List String) "words"),
      file := ← j.getObjValAs? _ "file",
      column := ← j.getObjValAs? _ "column"}
deriving instance ToJson, FromJson for WordArithmetic
instance : ToJson ArithmeticMode := ⟨fun mode => toJson mode.text⟩
instance : FromJson ArithmeticMode where
  fromJson? j := do
    let text ← j.getStr?
    let some mode := ArithmeticMode.parse? (text.splitOn " ")
      | throw s!"unknown arithmetic mode {text}"
    return mode
deriving instance ToJson, FromJson for Procedure
deriving instance ToJson, FromJson for TableType
deriving instance ToJson, FromJson for ScopedPlace
deriving instance ToJson, FromJson for TaskObservation
deriving instance ToJson, FromJson for LabelDuties
deriving instance ToJson, FromJson for Declaration
deriving instance ToJson, FromJson for Module

end Vive.Source
