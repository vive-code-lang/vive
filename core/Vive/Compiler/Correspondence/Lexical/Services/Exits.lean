-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Encoding
import Vive.Surface.Lowering.Emit

/-! Read the result layout of a package procedure. Its named payload
    places select positions relative to the trailing output frame. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core (Result)

private def positions (outs : Array String) (e : Surface.ExitProjection) : Result ExitMap := do
  let fields ← e.payload.toList.mapM fun n => do
    let some i := outs.findIdx? (· == n) | throw s!"missing output place '{n}'"
    return i
  return {tag := e.tag.toUInt64,fields}

def Encoding.ofLayout (layout : Surface.ProcedureLayout) : Result Encoding := do
  let some exits := layout.exits | return .packet
  let some left := exits.find? (·.success) | throw "missing success projection"
  let some right := exits.find? (!·.success) | throw "missing refusal projection"
  return .split ⟨layout.outputs.size,← positions layout.outputs left,← positions layout.outputs right⟩

end Vive.Compiler.Correspondence.Lexical
