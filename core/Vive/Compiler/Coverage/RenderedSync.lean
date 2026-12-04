-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.ProviderUnit
import Vive.C.Sync.Workers.Link
import Vive.C.Sync.Source.Comparison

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

private def handshake (graph : Checked) (root : String) (units : Products) : Option Value := do
  let p := graph.declineAssembly
  let r ← C.Sync.Source.reference p root
  let source ← C.Sync.Joined.certify? p r.body
  let timed := C.Sync.Source.select r.found source.config source.seed
  let lowering := Thunk.mk fun _ => (publicRequest.prepare graph root).map (·.lowering)
  match providerUnit graph root {units with lowering} with
  | .error why => return unsupported graph root none why
  | .ok (m,u,exported) =>
    let worker := m.symbol root
    if exported && C.Sync.Native.target u publicRequest.symbol != some worker then
      return unsupported graph root none "expected the masked public wrapper and publication on success"
    match C.Sync.Native.certify (C.Sync.Native.program u) worker source.config source.seed with
    | .error why => return unsupported graph root none why
    | .ok target =>
      let wrapper := if exported then ["ViveProofs.Protocols.Sync.IssuedJoin.Issued.realizes"] else []
      let claim := conditional (wrapper ++ ["Vive.C.Sync.Native.Plan.realizes","Vive.C.Sync.Native.Plan.returns",
          "Vive.C.Sync.Native.Plan.launched","Vive.C.Sync.Native.Plan.terminates","Vive.C.Sync.Joined.covers_iff"])
        ["Every completed source execution through the installed runtime has an emitted worker execution with the same status, word, complete primitive journal and final allocation table",
         "After a successful launch the worker returns exactly when its selector list contains the ordered subsequence right, right, left, left, right, right, right. The result is " ++ toString source.config.final_ ++ ". Every fair sequence of primitive selections reaches this result",
         "Allocation failure refuses, launch refusal returns zero, and all completed paths restore the prior allocation table"]
        ["The supplied sync.c satisfies Vive.C.Sync.Runtime.Installed. Primitive effects follow the modeled atomic order, allocation returns fresh live handles or fails, and counts fit 64-bit size_t",
         "Valid caller storage, ordinary synchronous calls, successful cancellation masking, restoration and join of any created thread, and the modeled C and pthread operations",
         "The termination claim assumes each actor is selected arbitrarily late by the primitive scheduler"]
      let claim := counted claim [("pairedStates",encode target.closure.nodes.length)]
      let more := match timed with
        | .error _ => claim
        | .ok t =>
          let public_ := if exported then ["ViveProofs.Protocols.Sync.IssuedJoin.Issued.equivalent","ViveProofs.Protocols.Sync.IssuedJoin.Issued.source_fair"] else []
          let report := conditional (public_ ++ ["Vive.C.Sync.Source.Checked.worker","Vive.C.Sync.Source.Checked.behaviors",
              "Vive.C.Sync.Source.Plan.fair","Vive.C.Sync.Source.Plan.round_robin","Vive.C.Sync.Native.Plan.launched","Vive.C.Sync.Native.Plan.terminates"])
            ["The source scheduler and the emitted worker have equal sets of returned observations. An observation includes status, staged word, complete chronological primitive calls and replies, and the final atomic allocation table",
             "Every fair source instruction schedule finishes for any launch admission policy, including the ordinary round-robin priorities. After successful launch each result is " ++ toString source.config.final_ ++ " after the winning exchange, cancellation and cleanup",
             "A launched C execution returns exactly when its primitive selector list contains the ordered subsequence right, right, left, left, right, right, right. Every fair primitive selector reaches this point",
             "Allocation failure refuses, launch refusal returns zero, and every completed path restores the initial allocation table"]
            ["The supplied sync.c satisfies Vive.C.Sync.Runtime.Installed and effects follow its modeled atomic order. Each reached allocation fails or supplies a fresh non-null handle. The source proof establishes live operands and space in the 64-bit reference counts for each subsequent primitive",
             "Valid caller storage, ordinary synchronous calls, successful cancellation masking, restoration and join of created threads, and the modeled C and pthread operations",
             "For termination the source priorities are even and odd arbitrarily late, and the C primitive scheduler selects each actor arbitrarily late"]
          counted report [("pairedStates",encode target.closure.nodes.length),("sourcePairedStates",encode t.plan.closure.nodes.length),
            ("openingInstructions",encode t.plan.opened.length),("returnInstructions",encode t.plan.joined.route.length)]
      return withField more "stage" (encode (if exported then "export" else "lowering"))

def renderedSyncReports (graph : Checked) (root : String) (units : Products) : List (String × Value) :=
  let p := graph.declineAssembly
  let rows := p.procs.filterMap fun q => (Role.named q.decl.sourceName).map (q,·)
  let join := (handshake graph root units).toList.map ("renderedHandshake",·)
  if rows.isEmpty then join else
  let claim := match providerUnit graph root units with
    | .error why => unsupported graph root none why
    | .ok (m,u,ext) => synchronize p rows m u ext
  [("renderedAtomics",claim)] ++ join

end Vive.Compiler.Coverage
