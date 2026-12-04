-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Public

/-! Read a unit with its provider prototypes. Use the public unit
    when available. Private lowering also makes the method bodies
    available for inspection before an explicit provider grant. -/
namespace Vive.Compiler.Coverage

open Core

def providerUnit (graph : Checked) (root : String) (units : Products) : Result (Native.Module × C.TranslationUnit × Bool) := do
  if let .ok export_ := units.external.get then
    if let .ok call := publicRequest.prepare graph root then return (call.lowering.toModule,export_.unit,true)
  let l ← units.lowering.get
  let e ← Rendered.Emitted.read l
  let ps ← Native.checkForeignSymbols l publicRequest.symbol
  let headers := ps.map fun (sym,ty) => Native.foreignPrototype sym ty
  return (l.toModule,{e.unit with declarations := e.unit.declarations ++ headers},false)

end Vive.Compiler.Coverage
