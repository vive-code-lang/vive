-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Request
import Vive.Compiler.Rendered.Emitted

namespace Vive.Compiler.Coverage
open Core

def publicRequest : Rendered.Request := {symbol := "vive_entry"}

/-- Each reader can ask for the private workers, the workers prepared for
    the public ABI, or the actual export from the original checked input.
    Compute each product at most once for this optimizer selection. -/
structure Products where
  request : Rendered.Request
  lowering : Thunk (Result Native.Lowering)
  publicLowering : Thunk (Result Native.Lowering)
  external : Thunk (Result C.Export)

def products (input graph : Checked) (root : String) (options : Optimizer.Options := {}) : Products :=
  let request := {publicRequest with options.optimizer := options}
  { request
    lowering := Thunk.mk fun _ => Native.Lowering.prepare graph root "" false (boundary := .host) (options := options)
    publicLowering := Thunk.mk fun _ => (request.prepare graph root).map (·.lowering)
    external := Thunk.mk fun _ => request.emit input root }

/-- Checks of the private workers share one rendering of the prepared lowering. -/
structure WorkerProduct where
  lowering : Native.Lowering
  emitted : Thunk (Result (Rendered.Emitted lowering)) := Thunk.mk fun _ => Rendered.Emitted.read lowering

def Products.workers (units : Products) : Result WorkerProduct :=
  units.lowering.get.map fun l => {lowering := l}

/-- Before an explicit provider grant, the private unit can still expose
    method bodies and the selected provider prototypes. -/
def Products.providerUnit (units : Products) : Result (Native.Module × C.TranslationUnit × Bool) := do
  if let .ok export_ := units.external.get then
    if let .ok l := units.publicLowering.get then return (l.toModule,export_.unit,true)
  let l ← units.lowering.get
  let u ← l.render
  let ps ← Native.checkForeignSymbols l units.request.symbol
  return (l.toModule,{u with declarations := u.declarations ++ Native.foreignPrototypes ps},false)

end Vive.Compiler.Coverage
