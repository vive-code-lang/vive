-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Compiler.Coverage.File
import ViveProofs.Ownership.Lexical
import ViveProofs.Expressions.Resources

open Vive.Core Vive.Compiler Vive.Compiler.Correspondence

run_cmd do
  let dir := "../../surface/tests/"
  let provider := dir ++ "resources/count-iteration/preserved/provider.vive"
  let host := dir ++ "host-fields/captures/provider.vive"
  let ordering := dir ++ "host-ordering/algorithm/provider.vive"
  for (path,lib,name) in [
      ("host-ordering/algorithm/source.vive",ordering,"run"),
      ("host-ordering/captured/candidate.vive",ordering,"run"),
      ("host-fields/captures/text-slice.vive",host,"run"),
      ("host-fields/captures/indexed/candidate.vive",host,"called"),
      ("numeric/shifts/host.vive",host,"run"),
      ("numeric/bitwise/host.vive",host,"selected"),
      ("numeric/division/host.vive",host,"run"),
      ("collections/counted/candidate.vive","../../core/std/owned_vector.vive","run"),
      ("pattern-in-scope/sources/helper/keep.vive",provider,"read_work"),
      ("pattern-scope-composition/sources/modules/entry.vive",provider,"run")] do
    let files ← Coverage.loadFile (dir ++ path) (some lib)
    let .client cat := files.evidence | throwError "missing lexical catalogue"
    let proof ← IO.ofExcept (ViveProofs.Ownership.Lexical.certify files.program cat name)
    if path == "host-fields/captures/text-slice.vive" then
      let q := proof.family.worker
      let mut tested := false
      for (instr,pc) in q.code.zipIdx do
        let .step (.host (.textEq x _)) y n := instr | continue
        let changed := q.withCode (q.code.set! pc (.step (.host (.textEq x x)) y n))
        let graph := {proof.graph with procs := proof.graph.procs.map fun w => if w.decl.name == name then changed else w}
        if (Lexical.Owned.certifyProgram cat graph proof.named name).isOk then
          throwError "accepted comparison against the same host field"
        tested := true
      unless tested do throwError "missing host text comparison"
    if !path.startsWith "pattern-scope-composition/" then continue
    -- Mutate the linked pure fallback called by a refutable binding
    -- in a helper of the owning worker. Its new literal is in-domain.
    let some target := proof.graph.procs.find? (·.decl.sourceName == "fallback") | throwError "missing linked fallback"
    let mut tested := false
    for (instr,pc) in target.code.zipIdx do
      let .step (.set dst (.lit 0)) y n := instr | continue
      let changed := target.withCode (target.code.set! pc (.step (.set dst (.lit 17)) y n))
      let procs := proof.graph.procs.map fun q => if q.decl.name == target.decl.name then changed else q
      let graph := {proof.graph with procs}
      unless (Typing.certify graph name).isOk do throwError "expected a well-typed alternate body"
      if (Lexical.Owned.certifyProgram cat graph proof.named name).isOk then
        throwError "accepted changed literal in a recursively interpreted helper"
      tested := true
    unless tested do throwError "missing original literal"

  -- The converse reconstructs each request from public operands.
  let heap := "../../core/bench/algorithms/heap.vive"
  let repeated := "temporary-words/slot-budget/peer/"
  let countResource := "../../surface/authoring/count-resource/control.vive"
  let four := dir ++ "resources/stack-four/library.vive"
  let quiet := "resources/stack-four/controls/count-single-owner.vive"
  let counted := "collections/counted/candidate.vive"
  let vector := "inference/private-resource-view-results/candidate/application.vive"
  let vectorLib := "../../core/std/vector_transfer.vive"
  let scopedDir := "context/scoped-recovery/"
  let outcomes := dir ++ "resources/finalizer-owned-results/provider.vive"
  for (path,lib,name) in [
      ("host-fields/captures/text-slice.vive",host,"run"),
      ("numeric/shifts/host.vive",host,"run"),
      ("resources/count-iteration/acquirers/refusals/inner-for-endpoint-in-while/source.vive",countResource,"run"),
      (repeated ++ "retained-16.vive",dir ++ repeated ++ "provider.vive","run"),
      ("modules/composition/entry.vive",dir ++ "modules/composition/host-provider.vive","compute"),
      ("libraries/utf8/source.vive","../../core/bench/owned-octets/measure.vive","window"),
      ("algorithms/one-head-history/source.vive",heap,"run"),
      ("resources/count-iteration/additional/owning-zero-exit/candidate.vive",countResource,"early"),
      ("iteration/function-count-owner-limit/fences/count-two-owner-candidate.vive",vectorLib,"run"),
      ("libraries/variant-results/owners.vive",dir ++ "libraries/variant-results/provider.vive","receive"),
      ("resources/count-iteration/additional/nested/candidate.vive",countResource,"scan_nested"),
      (quiet,four,"probe"),
      ("resources/count-four/program.vive",four,"run"),
      ("resources/count-four/scopes/program.vive",four,"run"),
      (counted,"../../core/std/owned_vector.vive","run"),
      ("host-ordering/captured/candidate.vive",ordering,"run"),
      (vector,vectorLib,"is_empty"),
      (vector,vectorLib,"same_pop"),
      ("pattern-scope-composition/normal-tools/after.vive",provider,"via_read"),
      (scopedDir ++ "candidate-main.vive",dir ++ scopedDir ++ "core-controls/provider.vive","worker"),
      ("resources/finalizer-owned-results/copyable-nonzero-payload.vive",outcomes,"run")] do
    let files ← Coverage.loadFile (dir ++ path) (some lib)
    let .client cat := files.evidence | throwError "missing lexical catalogue"
    let some worker := files.program.procs.find? (fun q => q.decl.origin == files.root && q.decl.sourceName == name)
      | throwError "missing lexical worker {name}"
    let name := worker.decl.name
    let local_ ← IO.ofExcept (ViveProofs.Ownership.Lexical.certify files.program cat name)
    let verified ← IO.ofExcept local_.equivalence
    if path == counted || path == quiet then
      let worker := verified.worker
      let mut changed := false
      for (instr,pc) in worker.code.zipIdx do
        let .step (.bin .add dst src (.lit 1)) y n := instr | continue
        let altered := worker.withCode (worker.code.set! pc (.step (.bin .add dst src (.lit 0)) y n))
        let g := {local_.graph with procs := local_.graph.procs.map fun q => if q.decl.name == name then altered else q}
        if path == quiet && (Lexical.Owned.Exact.progress g altered).isOk then
          throwError "accepted a silent loop with a stationary index"
        if (Lexical.Owned.Exact.verify verified.source g).isOk then
          throwError "accepted unchanged index at counted backedge"
        changed := true
        break
      unless changed do throwError "missing count increment"
    if path == vector then
      unless (verified.source.contracts name).grants == [0] do throwError "missing public grant in vector reply"
    if path == scopedDir ++ "candidate-main.vive" then
      let worker := verified.worker
      let mut found := false
      for (ins,pc) in worker.code.zipIdx do
        let .step (.caseOf i 1 fields false) y n := ins | continue
        if pc != n then continue
        let again : Instr := .step (.caseOf i 0 fields false) y n
        let wrong := worker.withCode (worker.code.set! pc again)
        if (Lexical.Owned.Exact.rank local_.graph wrong).isOk then
          throwError "accepted a repeated test of the already excluded tag"
        found := true
      unless found do throwError "missing exhaustive variant case"
    let wrong := {verified.source with contracts := fun n =>
      let before := verified.source.contracts n
      if n == name then {before with width := before.width + 1} else before}
    if (Lexical.Owned.Exact.verify wrong local_.graph).isOk then
      throwError "accepted an extra public result lane"

-- Each lexical caller retains one lease while its helper runs. The
-- supplied fault releases both suspended storage owners in stack order.
private def nested : String := "module leased_fault;
domain Code = 0..7;
domain Done = 0..0;
resource Lease using finish;
open_a() -> Result[Lease,Code];
finish(take lease:Lease) -> Result[Done,Code];
explode() -> Result[Done,Code];

inner() -> Result[Done,Code] {
  using keep b := open_a();
  val := explode()?;
  closed := finish(b)?;
  return Ok(val);
}

pub run() -> Result[Done,Code] {
  using keep a := open_a();
  val := inner()?;
  closed := finish(a)?;
  return Ok(val);
}"

private def leases : String := "sealed variant Lease = Issued storage:owner

proc open_a in lease?:Lease code?:word ok lease code err code
  locals storage:owner
  set code 0
  owner.from storage code else refused
  inject lease Issued storage
  return ok
refused:
  return err
end

proc finish in lease:Lease code?:word ok code err code
  drop lease
  set code 0
  return ok
end

proc explode in code?:word ok code err code
  fault
end"

run_cmd do
  let path := "nested.vive"
  let client := Vive.Surface.ModuleGraph.single path nested (← IO.ofExcept (Vive.Surface.parseModule path nested))
  let lib ← IO.ofExcept (Coverage.ProviderSource.admit { texts := [("leases.vive",leases)] })
  let files ← IO.ofExcept (lib.bind client)
  let .client cat := files.evidence | throwError "missing leased client"
  let invoke ← IO.ofExcept (ViveProofs.Ownership.Lexical.certify files.program cat "run")
  let cert ← IO.ofExcept invoke.equivalence
  if decide (Lexical.Owned.Exact.InertCallers cert.source invoke.graph) then throwError "missed suspended lease"
  if decide (Lexical.Owned.Exact.InertContexts cert.source invoke.graph cert.original.notes) then
    throwError "classified a live suspended owner as inert"
  let earlier := nested.replace "  using keep a := open_a();\n  val := inner()?;" "  val := explode()?;\n  using keep a := open_a();"
  let parsed ← IO.ofExcept (Vive.Surface.parseModule path earlier)
  let before ← IO.ofExcept (lib.bind (Vive.Surface.ModuleGraph.single path earlier parsed))
  let .client original := before.evidence | throwError "missing early fault client"
  let site ← IO.ofExcept (ViveProofs.Ownership.Lexical.certify before.program original "run")
  let image ← IO.ofExcept site.equivalence
  unless decide (Lexical.Owned.Exact.InertContexts image.source site.graph image.original.notes) do
    throwError "missed the vacant lease before its acquisition"
  -- One lease per caller, two leases in one caller, then a fault from
  -- the first implicit finalizer after propagation of a refusal.
  let two := nested.replace "  val := inner()?;" "  using replace b := open_a();\n  val := explode()?;\n  endb := finish(b)?;"
  let failing := (leases.replace "  drop lease\n  set code 0\n  return ok" "  fault")
    |>.replace "proc explode in code?:word ok code err code\n  fault" "proc explode in code?:word ok code err code\n  set code 3\n  return err"
  for (input,source) in [(nested,leases),(two,leases),(two,failing)] do
    let client := Vive.Surface.ModuleGraph.single path input (← IO.ofExcept (Vive.Surface.parseModule path input))
    let lib ← IO.ofExcept (Coverage.ProviderSource.admit { texts := [("leases.vive",source)] })
    let files ← IO.ofExcept (lib.bind client)
    let .client cat := files.evidence | throwError "missing leased client"
    let invoke ← IO.ofExcept (ViveProofs.Ownership.Lexical.certify files.program cat "run")
    let cert ← IO.ofExcept invoke.equivalence
    let snapshot := ViveProofs.Supplied.Snapshot.ofGraph { texts := [("leases.vive",source)] } client
    let captured ← IO.ofExcept (ViveProofs.Expressions.Resources.certify snapshot "run")
    let _ ← IO.ofExcept captured.protocol
    unless captured.ordered do throwError "missing captured release order"
    unless decide (Lexical.Owned.Exact.Disposition.Valid cert.source invoke.graph cert.original.notes) do
      throwError "missing source order for suspended leases"
    let args := cert.worker.decl.args.toArray.map fun _ => none
    let ran := Reference.Machine.exec invoke.graph {} 400 (Reference.Machine.frame cert.worker args) [] {}
    let .ok (.fault _,mem) := ran | throwError "missing declared provider fault"
    unless mem.released == #[1,0] && mem.held == 0 do throwError "incorrect lease unwind"
  let strict := leases.replace "sealed variant Lease = Issued" "resource Lease"
    |>.replace "inject lease Issued" "pack lease"
    |>.replace "  drop lease" "  locals storage:owner\n  unpack lease storage\n  drop storage"
  let lib ← IO.ofExcept (Coverage.ProviderSource.admit { texts := [("leases.vive",strict)] })
  let .error err := lib.bind client | throwError "accepted a mandatory lease at an explicit fault"
  unless (err.splitOn "no implicit disposer").length > 1 do throwError "unexpected mandatory lease error {err}"
