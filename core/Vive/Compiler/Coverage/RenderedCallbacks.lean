-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.ProviderUnit
import Vive.Compiler.Coverage.CallbackClients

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
  let claim := conditional (names ++ ["Vive.Compiler.Rendered.Callbacks.Binding.captured","Vive.C.Callback.Image.invoke","Vive.C.Callback.Image.first_fault","Vive.C.Callback.Adapter.silenced"])
    ["The actual provider prototype, stack context, trampoline, enclosing adapter and callback worker signature agree with the selected source declarations",
     "Every finite synchronous dialogue preserves the order and values of submitted arguments, including each pointer and extent. Callback invocations see the current receiver, including edits retained on refusal",
     "The adapter binds the context fields in declaration order. Given the original captured views at handler entry, a Reference execution retains those descriptors on either ordinary return",
     "Both the trampoline and the adapter publish the staged word on success. Ordinary refusal preserves the previous output. A fault suppresses further calls of the worker and propagates past the provider even if it reports success"]
    ["At each reached call the worker supplies its status, current context and initialized successful result. The host uses the declared argument shapes",
     "The host returns synchronously with an initialized successful result and keeps the context private and within its lifetime. The worker and host have separate valid writable results",
     "C layout, headers, calling convention and compilation preserve the modeled parameter objects and pointer/length descriptors"]
  let report := withField claim "stage" (encode (if external_ then "export" else "lowering"))
  return withField (counted report [("adapters",encode rows.length)]) "instances" (.array entries.reverse)

def renderedCallbackReports (graph : Checked) (root : String) (units : Products) : List (String × Value) :=
  let rows := graph.procs.filter (·.decl.callback.isSome)
  if rows.isEmpty then [] else
  let (summary,client) := match providerUnit graph root units with
    | .error why =>
      let issue := unsupported graph root none why
      (issue,issue)
    | .ok (m,u,ext) =>
      let client := match callbackClient graph.declineAssembly m u root with
        | .ok ok => withField ok "stage" (encode (if ext then "export" else "lowering"))
        | .error why => unsupported graph root none why
      (adapters graph rows m u ext,client)
  [("renderedCallbacks",summary),("renderedCallbackClient",client)]

end Vive.Compiler.Coverage
