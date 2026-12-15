-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Qualified
import Vive.Compiler.Coverage.Products
import Vive.Compiler.ProofReport.Claims
import Vive.C.Sync.Workers.Link
import Vive.C.Sync.Source.Comparison
import Vive.C.Sync.Lock.Typed.Observed
import Vive.C.Sync.TaskPair.Comparison
import Vive.C.Sync.Carried.Observed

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

private def prefixedUnit (units : Products) :=
  Products.providerUnit {units with lowering := units.publicLowering}

private def handshake (graph : Checked) (root : String) (units : Products) : Option Value := do
  let p := graph.declineAssembly
  let r ← C.Sync.Source.reference p root
  let source ← C.Sync.Joined.certify? p r.body
  let timed := C.Sync.Source.select r.found source.config source.seed
  match prefixedUnit units with
  | .error why => return unsupported graph root none why
  | .ok (m,u,exported) =>
    let worker := m.symbol root
    if exported && C.Sync.Native.target u units.request.symbol != some worker then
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

open C.Sync.Lock in
private def mutexEdit (graph : Checked) (root : String) (units : Products) : Option Value := do
  let p := graph.declineAssembly
  let r ← Typed.reference p root
  let c ← suggest p r.body
  let _ ← Typed.select r.found c
  match prefixedUnit units with
  | .error why => return unsupported graph root none why
  | .ok (m,u,pub) =>
    let worker := m.symbol root
    unless Plan (program u) worker c do return unsupported graph root none "expected the same shared edit and recovery in the emitted worker"
    if pub && target u units.request.symbol != some worker then return unsupported graph root none "expected the masked public caller"
    let names := if pub then ["ViveProofs.Protocols.Sync.Locks.Issued.corresponding","ViveProofs.Protocols.Sync.Locks.Issued.realizes","ViveProofs.Protocols.Sync.Locks.Issued.observed","ViveProofs.Protocols.Sync.Locks.Issued.budget"] else []
    let report := conditional (names ++ ["Vive.C.Sync.Lock.Typed.Checked.worker","Vive.C.Sync.Lock.Typed.Plan.returns","Vive.C.Sync.Lock.Plan.fuel","Vive.C.Sync.Lock.Typed.Checked.returned"])
      [s!"After successful creation the source and emitted client both add the input to {c.initial}. If the second try-lock succeeds, they add {c.accepted} for inputs below {c.limit} and {c.refused} otherwise, modulo 2^64. A declined try-lock preserves the first sum, including edits made by the refusing callback",
       "For each finite retry sequence, all completed source and C invocations agree on the returned observations. The C budget must cover exactly the operation count. Both have executions with the same logical payload history and its physical descriptor operations. Captured source provider calls agree with the payload history, and both shared tables, buffer allocations and reservation credits return to their original values",
       "Refusal by the buffer allocator, shared allocator or mutex initializer propagates through both callers. The public export publishes a result only on success"]
      ["The supplied sync.c and vive_core.h satisfy the shared provider and dense buffer descriptions. Each successful allocation returns fresh disjoint storage, and the source budget and provider supply agree with the physical decisions at the reached calls",
       "A finite number of errors before successful blocking acquisition and positive count observations before successful close. Valid caller storage, ordinary synchronous calls, successful mask and restore and the modeled C and pthread operations"]
    return withField report "stage" (encode (if pub then "export" else "lowering"))

open C.Sync.TaskPair in
private def taskPair (graph : Checked) (root : String) (units : Products) : Option Value := do
  let p := graph.declineAssembly
  let r ← C.Sync.Source.reference p root
  let c ← suggest p r.body
  let pl ← (select r.found c).toOption
  match prefixedUnit units with
  | .error why => return unsupported graph root none why
  | .ok (m,u,pub) =>
    let worker := m.symbol root
    if pub && Generated.target u units.request.symbol != some worker then return unsupported graph root none "expected the masked public caller"
    match Generated.certify (program u) worker c with
    | .error why => return unsupported graph root none why
    | .ok client =>
      let names := if pub then ["ViveProofs.Protocols.Sync.TaskPair.Issued.equivalent","ViveProofs.Protocols.Sync.TaskPair.Issued.criterion"] else []
      let report := conditional (names ++ ["Vive.C.Sync.TaskPair.Selected.worker","Vive.C.Sync.TaskPair.Selected.criterion",
          "Vive.C.Sync.TaskPair.Typed.Gate.results","Vive.C.Sync.TaskPair.Generated.PlanAt.jobs","Vive.C.Sync.TaskPair.Generated.Plan.finished"])
        [s!"The source and emitted pthread caller have identical sets of returned observations, including the complete primitive journal and post-state. When the two jobs start, input zero yields two tagged errors and the result {c.bias+c.error}. A nonzero input yields two tagged successes and the input plus {c.success} modulo 2^64",
          "Allocator refusal propagates, launch refusal returns the initial word, and every completed join releases both token references. For input zero the sibling can poll the clear flag any finite number of times before the primary signal. It then observes cancellation and signals its own refusal",
          s!"After launching with input zero the source scheduler terminates exactly when at least {pl.needed} even priorities occur after the launch. The emitted primitive order must contain left, right, right as a subsequence. Every fair schedule suffices. For nonzero input the children complete with any priority sequence"]
        ["The supplied sync.c is accepted by Vive.C.Sync.Runtime.Installed. The two clients share a launch-independent allocator decision of refusal or a fresh non-null handle, and atomic effects follow the modeled linearization order",
          "Valid disjoint storage for generated frames and caller outputs. The C toolchain and pthread calls implement the modeled word arithmetic, tagged unions, conditional launch, successful cancellation masking and restoration, and join of any started sibling"]
      let report := counted report [("primaryTurns",encode pl.needed),("pollingStates",encode (client true).closure.nodes.length),
        ("typedPollingStates",encode (pl.plan true).closure.nodes.length)]
      return withField report "stage" (encode (if pub then "export" else "lowering"))

open C.Sync.Carried in
private def transferMethods (graph : Checked) (root : String) (units : Products) : Option Value := do
  let p := graph.declineAssembly
  let rows := p.procs.filterMap fun q => (C.Sync.Carried.role (Identifier.short q.decl.sourceName)).map (q,·)
  guard (!rows.isEmpty)
  match prefixedUnit units with
  | .error why => return unsupported graph root none why
  | .ok (m,u,pub) =>
    let mut methods := []
    let mut programs : Programs u := {}
    for (q,op) in rows do
      let sym := m.symbol q.decl.name
      let ref_ ← C.Sync.Source.reference p q.decl.name
      let some (linked,next) := linkWith ref_.found u sym op programs
        | return unsupported graph q.decl.name none "expected the same shared-cell transfer and live outcomes in the typed and emitted methods"
      programs := next
      let name := [("procedure",encode q.decl.name),("provider",encode op.symbol),("worker",encode sym)]
      let details := if op.payload.isSome then [("element",encode linked.target.ty.name),("elementBytes",encode linked.target.ty.size.toNat)] else []
      methods := object (name ++ details) :: methods
    let names := if pub then ["ViveProofs.Protocols.Sync.Transfers.Issued.serves","ViveProofs.Protocols.Sync.Transfers.Issued.invokes"] else []
    let report := conditional (names ++ ["Vive.C.Sync.Carried.Linked.serves","Vive.C.Sync.Carried.Linked.invokes","Vive.C.Sync.Carried.Linked.observed","Vive.C.Sync.Carried.Plan.fuel","Vive.C.Sync.Carried.Packed.preserved"])
      ["For each listed method the actual source scheduler and the emitted worker execute the same element transfers and shared provider operations. Their status and live output frames agree, and the typed handle table is the projection of the entire physical table after the call",
       "Creation publishes a pair of handles or returns the element after refusal. Retain and release change the share count. A successful lock moves the element to the caller, and unlock installs its current value. Close returns the element and retires both allocations when it observes the final release. The journal includes any finite sequence of failed blocking acquisitions",
       "Every live shared cell still has a distinct backing allocation holding one complete element. The logical ledger records each attempted creation and the retirement of its carrier"]
      ["The supplied sync.c and vive_core.h satisfy the parsed provider and allocation contracts. The initial typed table is the projection of well-formed disjoint shared cells, and a returned guard keeps its original backing address",
       "The reached raw call is enabled at the current count and owner, a new allocation fails or returns fresh storage, and a blocking lock eventually succeeds after its earlier errors. The final close observation is coherent with the current count. The source budget and provider supply match these choices, and each physical payload is interpreted as its corresponding typed object",
       "Valid typed C storage and whole-object assignment, 64-bit size_t and handles, initialized live operands, and the modeled allocator, mutex and atomic operations"]
    let result := withField report "stage" (encode (if pub then "export" else "lowering"))
    return withField (counted result [("workers",encode methods.length)]) "instances" (.array methods.reverse)

def renderedSyncReports (graph : Checked) (root : String) (units : Products) : List (String × Value) :=
  let p := graph.declineAssembly
  let rows := p.procs.filterMap fun q => (Role.named (Identifier.short q.decl.sourceName)).map (q,·)
  let join := (handshake graph root units).toList.map ("renderedHandshake",·) ++
    (mutexEdit graph root units).toList.map ("renderedMutexEdit",·) ++ (taskPair graph root units).toList.map ("renderedTaskPair",·) ++
    (transferMethods graph root units).toList.map ("renderedSharedCells",·)
  if rows.isEmpty then join else
  let claim := match units.providerUnit with
    | .error why => unsupported graph root none why
    | .ok (m,u,ext) => synchronize p rows m u ext
  [("renderedAtomics",claim)] ++ join

end Vive.Compiler.Coverage
