-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Codec.Type
import Vive.Source.Syntax

/-! Package transport for lexical declarations and source modules. -/
namespace Vive.Source
open Lean
open scoped Compiler.Package.TreeCodec

private instance {α} [ToJson α] : ToJson (Thunk α) := ⟨fun t => toJson t.get⟩
private instance {α} [FromJson α] : FromJson (Thunk α) := ⟨fun j => Thunk.pure <$> fromJson? j⟩

deriving instance ToJson, FromJson for SlotMode, Formal, Field, Exit
private instance : ToJson Transfers := ⟨fun t => toJson t.names⟩
private instance : FromJson Transfers := ⟨fun j => Transfers.ofList <$> fromJson? j⟩
deriving instance ToJson, FromJson for LogicalCall, Signature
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
deriving instance ToJson, FromJson for Procedure, TableType, WorkerBody, WorkerSite, ScopedPlace, TaskObservation, LabelDuties,
  Declaration, Module

end Vive.Source
