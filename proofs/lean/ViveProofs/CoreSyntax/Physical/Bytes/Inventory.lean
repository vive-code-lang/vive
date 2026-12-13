-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.Rows

/-! All physical bytefield headers enter the corresponding module
    inventory at the original source location and in source order. -/
namespace ViveProofs.CoreSyntax.Physical.Bytes
open Vive.Core (Line)
open Vive.Source (Module Declaration)
open Vive.Frontend (Inputs parseModule locatedLine)
open Vive.Frontend.Inputs (classify)
open Linked (RowKind)

abbrev original := RowKind.fields.original
abbrev lines : Module → List Line := RowKind.fields.lines

theorem byte_item_iff : classify path d = .ok (.byteFields ln) ↔
    d.header.words.head? = some "bytefields" ∧ locatedLine path d.header = ln := RowKind.fields.classify_iff

theorem inventory (h : parseModule m = .ok f) : f.byteFields.toList = lines m := RowKind.fields.inventory h

theorem inventories {modules : List Module} {files : List Inputs} (run : modules.mapM parseModule = .ok files) :
    files.flatMap (fun f => f.byteFields.toList) = modules.flatMap lines := RowKind.fields.inventories run

theorem lines_member : line ∈ lines m ↔ ∃ d ∈ m.declarations.toList,
    d.header.words.head? = some "bytefields" ∧ locatedLine (m.file.getD "") d.header = line := RowKind.fields.member

end ViveProofs.CoreSyntax.Physical.Bytes
