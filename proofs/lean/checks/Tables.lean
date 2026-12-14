-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Source.Module
import ViveProofs.Tables

open Vive.Compiler.Correspondence.Tables

run_cmd
  let path ← IO.FS.realPath "../../core/tests/integration/source_forms/table_rows/data.vive"
  let files ← Vive.Source.load path
  let original ← IO.ofExcept (ViveProofs.Tables.certify files "values")
  discard <| IO.ofExcept original.emit
  let raw := original.entry.source.raw
  for (index,expected) in [(0,some 257),(4,some 13),(5,none)] do
    unless (← IO.ofExcept (value raw index)) == expected do
      throwError "unexpected table item at index {index}"

  -- Equal word arrays at distinct widths have distinct layouts.
  let text ← IO.FS.readFile path
  let padded := text.replace "be\"" "be\"\\x00\\x00"
  let altered ← Vive.Source.load path [(path.toString,padded.replace "values u16" "values u32")]
  let wider ← IO.ofExcept (ViveProofs.Tables.certify altered "values")
  if (check wider.entry.source original.entry.proc).isOk then
    throwError "accepted a worker at a different declared width"

  let data := "table values u64\n  18446744073709551614 1 4\n"
  let files ← Vive.Source.load path [(path.toString,data)]
  let table ← IO.ofExcept (ViveProofs.Tables.certify files "values")
  let image := (← IO.ofExcept table.emit).worker.image
  let wrong := image.definition.text.replace "UINT64_C(3) *" "UINT64_C(4) *"
  let some parsed := Vive.C.Scalar.Parser.parseWorker wrong | throwError "expected a valid word calculation"
  if (Vive.Core.Native.ScalarC.Workers.certify image.proc parsed).isOk then
    throwError "accepted the wrong step for a wrapping table"
