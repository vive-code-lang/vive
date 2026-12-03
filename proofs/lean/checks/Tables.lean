-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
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
  let altered ← Vive.Source.load path [(path.toString,text.replace "values u16" "values u32")]
  let wider ← IO.ofExcept (ViveProofs.Tables.certify altered "values")
  if (check wider.entry.source original.entry.proc).isOk then
    throwError "accepted a worker at a different declared width"
