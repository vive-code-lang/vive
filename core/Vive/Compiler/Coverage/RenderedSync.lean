-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.ProviderUnit
import Vive.C.Sync.Workers.Link

/-! Check the atomic and cancellation wrappers present in the
    selected graph against their emitted worker and adapter paths. -/
namespace Vive.Compiler.Coverage

open Core ProofReport
open C.Sync.Workers (Role)
open JsonOutput (Value encode object)

private def synchronize (graph : Checked) (rows : List (CheckedProc × Role)) (m : Native.Module)
    (u : C.TranslationUnit) (external_ : Bool) : Value := Id.run do
  let prog := C.Callback.Workers.linked u
  let mut entries := []
  for (q,role) in rows do
    let sym := m.symbol q.decl.name
    let some _ := C.Sync.Workers.connectWith graph q u prog rfl sym role
      | return unsupported graph q.decl.name none "the source body, emitted worker and adapter must implement the selected atomic operation on both exits"
    entries := object [("provider",encode role.primitive.symbol),("procedure",encode q.decl.name),("worker",encode sym)] :: entries
  let names := if external_ then ["ViveProofs.Protocols.Sync.Issued.equivalent"] else []
  let claim := conditional (names ++ ["Vive.C.Sync.Workers.Binding.equivalent","Vive.C.Sync.Atomic.Checked.refines"])
    ["For each listed method, the selected source and its emitted C worker both complete through the same parsed runtime operation. The single raw request agrees on every operand and staged result",
     "The observed status, retained handles, clone identities, word results and provider post-state agree with the logical operation. A token check refuses exactly when the loaded word is nonzero"]
    ["Active provider definitions accepted by Vive.C.Sync.Atomic.Checked. The operations use the modeled linearized atomic order with 64-bit size_t and handles, fresh allocation or failure, live references and representable counts",
     "Valid disjoint caller cells matching the method signature, and the C toolchain and headers implementing the modeled unsigned operations, structs and calling convention"]
  let report := withField claim "stage" (encode (if external_ then "export" else "lowering"))
  return withField (counted report [("workers",encode rows.length)]) "instances" (.array entries.reverse)

def renderedSyncReports (graph : Checked) (root : String) (units : Products) : List (String × Value) :=
  let p := graph.declineAssembly
  let rows := p.procs.filterMap fun q => (Role.named q.decl.sourceName).map (q,·)
  if rows.isEmpty then [] else
  let claim := match providerUnit graph root units with
    | .error why => unsupported graph root none why
    | .ok (m,u,ext) => synchronize p rows m u ext
  [("renderedAtomics",claim)]

end Vive.Compiler.Coverage
