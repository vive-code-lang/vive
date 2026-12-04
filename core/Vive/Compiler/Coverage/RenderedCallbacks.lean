-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Public
import Vive.Compiler.Rendered.Callbacks.Binding

/-! Report each foreign adapter selected in a checked graph. The default query can inspect the lowered unit even when emitting a public export requires an explicit foreign-module grant. -/
namespace Vive.Compiler.Coverage

open Core ProofReport
open JsonOutput (Value encode object)

private def adapters (graph : Checked) (rows : List CheckedProc) (m : Native.Module) (u : C.TranslationUnit)
    (external_ : Bool) : Value := Id.run do
  let mut entries := []
  for q in rows do
    match Rendered.Callbacks.bind graph m u q.decl.name with
    | .error why => return unsupported graph q.decl.name none why
    | .ok b =>
      entries := object [("provider",encode b.symbol),("procedure",encode b.provider.decl.name),
        ("callback",encode b.target.decl.name),("worker",encode b.image.signature.name),
        ("exceptional",encode b.image.signature.exceptional)] :: entries
  let names := if external_ then ["ViveProofs.Protocols.Callbacks.Issued.dialogue","ViveProofs.Protocols.Callbacks.Issued.first_fault"] else []
  let claim := conditional (names ++ ["Vive.C.Callback.Image.invoke","Vive.C.Callback.Image.first_fault","Vive.C.Callback.Adapter.silenced"])
    ["The actual provider prototype, stack context, trampoline, enclosing adapter and callback worker signature agree with the selected source declarations",
     "Every finite synchronous dialogue preserves the order and values of submitted arguments, including each pointer and extent. Callback invocations see the current receiver, including edits retained on refusal",
     "Both the trampoline and the adapter publish the staged word on success. Ordinary refusal preserves the previous output. A fault suppresses further calls of the worker and propagates past the provider even if it reports success"]
    ["At each reached call the worker supplies its status, edited receiver and initialized successful result. The host uses the declared argument shapes",
     "The host returns synchronously with an initialized successful result and keeps the context private and within its lifetime. The worker and host have separate valid writable results",
     "C layout, headers, calling convention and compilation preserve the modeled parameter objects and pointer/length descriptors"]
  let report := withField claim "stage" (encode (if external_ then "export" else "lowering"))
  return withField (counted report [("adapters",encode rows.length)]) "instances" (.array entries.reverse)

def renderedCallbacks? (graph : Checked) (root : String) (units : Products) : Option Value := do
  let rows := graph.procs.filter (·.decl.callback.isSome)
  guard (!rows.isEmpty)
  if let .ok export_ := units.external.get then
    if let .ok call := publicRequest.prepare graph root then
      return adapters graph rows call.lowering.toModule export_.unit true
  match units.lowering.get with
  | .error why => return unsupported graph root none why
  | .ok l =>
    match Rendered.Emitted.read l with
    | .error why => return unsupported graph root none why
    | .ok e =>
      match Native.checkForeignSymbols l publicRequest.symbol with
      | .error why => return unsupported graph root none why
      | .ok ps =>
        let headers := ps.map fun (sym,ty) => Native.foreignPrototype sym ty
        return adapters graph rows l.toModule {e.unit with declarations := e.unit.declarations ++ headers} false

end Vive.Compiler.Coverage
