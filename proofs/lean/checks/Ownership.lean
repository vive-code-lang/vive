-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Compiler.Coverage.File
import ViveProofs.Ownership

/-! Read the declared provider and its actual Surface clients. The
two clients differ in the precedence of refused finalizers. Their
selected instructions must distinguish that case. -/
open Vive.Core Vive.Compiler Vive.Compiler.Correspondence

run_cmd
  let files := Std.HashMap.ofList [("std/vector.vive", ← IO.FS.readFile "../../surface/std/vector.vive")]
  let graph ← Vive.Surface.ModuleGraph.load "../../surface/tests/pattern-bindings/owners.vive" (files := files)
  let provider ← IO.ofExcept (Coverage.ProviderSource.admit (← Vive.Source.load "../../core/std/vector_transfer.vive"))
  let input ← IO.ofExcept (provider.bind graph)
  let reader := input.evidence.reader input.program
  discard <| IO.ofExcept (ViveProofs.Ownership.certifyWorkers input.program reader.catalog "run" .owners)

run_cmd
  let base := "../../surface/tests/"
  let cases := [("pattern-in-scope/additions/placement/before-acquisition.vive","../../surface/authoring/count-resource/control.vive","run"),
    ("modules/composition/boxes.vive",base ++ "modules/composition/host-provider.vive","add")]
  for (file,provider,name) in cases do
    let f ← Coverage.loadFile (base ++ file) (some provider)
    let .client catalog := f.evidence | throwError "missing catalog"
    let some worker := f.program.procs.find? (fun q => q.decl.origin == f.root && q.decl.sourceName == name)
      | throwError "missing marked worker"
    let body ← IO.ofExcept (ViveProofs.Ownership.certifyBody f.program catalog worker.decl.name)
    if (Marked.certify body.toSelection.source body.proc).isOk then throwError "unexpected leading prefix"
    let reports := Marked.claims body.toSelection.source body.proc (some body.graph)
    let some (.string "proved") := ProofReport.verdict? "markedAcquisition" reports | throwError "missing whole-body acquisition certificate"
    pure ()

run_cmd
  let base := "../../surface/tests/resources/stack-four/"
  let provider : System.FilePath := base ++ "library.vive"
  let client ← Coverage.loadFile "../../surface/spec/examples/scoped-duty-matches.vive" (some provider)
  let .client catalog := client.evidence | throwError "missing provider catalog"
  let keep ← IO.ofExcept <| ViveProofs.Ownership.certify client.program catalog "run_keep"
  let replace ← IO.ofExcept <| ViveProofs.Ownership.certify client.program catalog "run_replace"
  if (Marked.certify replace.toSelection.source keep.proc).isOk then
    throwError "the keep worker accepted a replacing source policy"
  for name in ["run_keep", "run_replace"] do
    discard <| IO.ofExcept (ViveProofs.Ownership.certifyBody client.program catalog name)
  -- Changing the last binding's policy can affect cleanup only after
  -- both owners have been acquired. The prefix certificate still applies.
  let source := keep.toSelection.source
  let .function fn := source.fn.decl.value | throwError "missing function"
  let .statements stmts := fn.body | throwError "missing statements"
  let .usingOwner p n e := stmts[1]! | throwError "missing second mark"
  let body := stmts.set! 1 (.usingOwner {p with text := "replace"} n e)
  let decl := {source.fn.decl with value := .function {fn with body := .statements body}}
  let mixed := {source with fn := {source.fn with decl}}
  discard <| IO.ofExcept (Marked.certify mixed keep.proc)
  if (Marked.Body.certify mixed keep.proc).isOk then throwError "the body ignored its last cleanup policy"
  let stack ← Coverage.loadFile (base ++ "program.vive") (some provider)
  let .client catalog := stack.evidence | throwError "missing provider catalog"
  for root in ["run3", "run4"] do
    discard <| IO.ofExcept (ViveProofs.Ownership.certifyBody stack.program catalog root)
    let c ← IO.ofExcept <| ViveProofs.Ownership.certify stack.program catalog root
    let a :: b :: rest := c.prefix_.plan.scopes | throwError "missing acquisition pair"
    -- The provider returns an intermediate scalar beside its owner.
    -- Check sensitivity to an erroneous selection of that slot.
    let wrong := {c.prefix_.plan with scopes := {a with output := 1} :: b :: rest}
    if (Marked.validate c.proc wrong.protocol).isOk then
      throwError "{root} accepted the wrong slot as the first acquired owner"

  -- The same two owners are live while a helper produces a record. Its
  -- field order determines the arithmetic and the primary error.
  let path := "../../surface/tests/resources/compound-failure-scopes/record-control.vive"
  let client ← Coverage.loadFile path (some provider)
  let .client catalog := client.evidence | throwError "missing provider catalog"
  let cert ← IO.ofExcept <| ViveProofs.Ownership.certifyBody client.program catalog "run_replace"
  let source := cert.toSelection.source
  let some fields := source.types.records["Pair"]? | throwError "missing pair"
  let types := {source.types with records := source.types.records.insert "Pair" fields.reverse}
  if (Marked.Body.certify {source with types} cert.proc).isOk then
    throwError "the body accepted a reversed record projection"

  -- Explicit generic vector providers are specialized by the linker.
  let path := "../../surface/tests/records/field-scopes/source.vive"
  let client ← Coverage.loadFile path (some "../../core/std/owned_vector.vive")
  let .client catalog := client.evidence | throwError "missing provider catalog"
  for root in ["keep", "replace"] do
    discard <| IO.ofExcept (ViveProofs.Ownership.certifyBody client.program catalog root)

  let path := "../../surface/tests/resources/count-compound-scopes/named-candidate.vive"
  let client ← Coverage.loadFile path (some provider)
  let .client catalog := client.evidence | throwError "missing provider catalog"
  discard <| IO.ofExcept (ViveProofs.Ownership.certifyBody client.program catalog "run_replace")

  -- This historical rejection now admits an iteration-local owner.
  -- Its acquisition and release repeat for each index in the argument.
  let path := "../../surface/tests/resources/count-four/scopes/negative/marked-acquisition-inside-count.vive"
  let client ← Coverage.loadFile path (some provider)
  let .client catalog := client.evidence | throwError "missing provider catalog"
  let c ← IO.ofExcept (ViveProofs.Ownership.certifyBody client.program catalog "probe")
  let source := c.toSelection.source
  let .function fn := source.fn.decl.value | throwError "missing function"
  let .statements stmts := fn.body | throwError "missing statements"
  let .count i endpoint body := stmts[1]! | throwError "missing counted loop"
  let stmts := stmts.set! 1 (.count i (.literal (endpoint.site.token "0") 0) body)
  let decl := {source.fn.decl with value := .function {fn with body := .statements stmts}}
  if (Marked.Body.certify {source with fn := {source.fn with decl}} c.proc).isOk then
    throwError "a zero-trip loop authorized the original iteration-local acquisitions"

  -- A helper acquires and settles an inner duty while its caller's
  -- duty remains live on the suspended stack.
  let path := base ++ "negative/acquiring-helper-with-live-caller.vive"
  let client ← Coverage.loadFile path (some provider)
  let .client catalog := client.evidence | throwError "missing provider catalog"
  let ws ← IO.ofExcept (ViveProofs.Ownership.certifyWorkers client.program catalog "probe")
  unless (Marked.Graph.scan catalog ws.named ws.graph).workers.length == 2 do throwError "missing inner scope"

  -- The unmarked public root delegates to a private marked worker.
  -- Its graph must reject a different policy in the private body.
  let base := "../../surface/tests/context/scoped-recovery/"
  let client ← Coverage.loadFile (base ++ "candidate-main.vive") (some (base ++ "core-controls/provider.vive"))
  let .client catalog := client.evidence | throwError "missing provider catalog"
  let ws ← IO.ofExcept (ViveProofs.Ownership.certifyWorkers client.program catalog "run")
  let [w] := (Marked.Graph.scan catalog ws.named ws.graph).workers | throwError "missing nested scope"
  let some i := Selection.instanceOf ws.named w.name | throwError "missing private instance"
  let .ok (some (.value source)) := catalog i.name | throwError "missing nested definition"
  let .function fn := source.fn.decl.value | throwError "missing nested function"
  let .statements stmts := fn.body | throwError "missing nested statements"
  let .usingOwner p n e := stmts[0]! | throwError "missing nested mark"
  let stmts := stmts.set! 0 (.usingOwner {p with text := "replace"} n e)
  let decl := {source.fn.decl with value := .function {fn with body := .statements stmts}}
  let nested := Authored.value {source with fn := {source.fn with decl}}
  let wrong := {catalog with bodies := catalog.bodies.insert i.name (Thunk.pure (.ok (some nested)))}
  if (ViveProofs.Ownership.certifyWorkers client.program wrong "run").isOk then
    throwError "unmarked caller accepted a changed private policy"

  -- The spec's composition example acquires five owners, opens a byte
  -- window, lends its first owner and edits the second through a helper.
  let base := "../../surface/tests/modules/composition/"
  let file ← Coverage.loadFile (base ++ "entry.vive") (some (base ++ "provider.vive"))
  let .client catalog := file.evidence | throwError "missing provider catalog"
  let c ← IO.ofExcept (ViveProofs.Ownership.certifyBody file.program catalog "compute")
  let source := c.toSelection.source
  unless Marked.count source == 5 do throwError "missing outer bindings"
  let some sig := source.types.signatures["boxes.add"]? | throwError "missing imported helper"
  let sig := {sig with modes := sig.modes.set! 2 .view}
  let types := {source.types with signatures := source.types.signatures.insert "boxes.add" sig}
  if (Marked.Body.certify {source with types} c.proc (some c.graph)).isOk then
    throwError "accepted a retained view in place of the edited owner"

  -- The helper accepts the full unsigned word as its count. Its temp
  -- belongs to one iteration and the captured endpoint stays fixed.
  let ws ← IO.ofExcept (ViveProofs.Ownership.certifyWorkers file.program catalog "compute")
  let workers := (Marked.Graph.scan catalog ws.named ws.graph).workers
  let some helper := workers.find? (·.method == some "counted") | throwError "missing recurrent helper proof"
  let some proc := ws.graph.findProc? helper.name | throwError "missing helper"
  let .ok (some (.value src)) := Whole.read catalog ws.named helper.name | throwError "missing stored definition"
  let source := Marked.selectProviders ws.named src
  let loop ← IO.ofExcept (Marked.Counted.certify source ws.graph proc)
  let loc := loop.location
  let wrong := {loc with positions := {loc.positions with index := loc.positions.endpoint}}
  if (Marked.Counted.certifyAt source ws.graph proc wrong).isOk then
    throwError "accepted the captured endpoint as the current index"

  -- Sample has different arm orders in the provider and its client.
  let records := ws.graph.records.map fun record => {record with cases := record.cases.reverse}
  if (Marked.Counted.certify source {ws.graph with records} proc).isOk then
    throwError "accepted reversed provider case identities"

  let .function fn := source.fn.decl.value | throwError "missing imported function"
  let .statements stmts := fn.body | throwError "missing imported statements"
  let .count name bound body := stmts[1]! | throwError "missing loop"
  let stmts := stmts.set! 1 (.count name bound body.pop)
  let decl := {source.fn.decl with value := .function {fn with body := .statements stmts}}
  if (Marked.Counted.certify {source with fn := {source.fn with decl}} ws.graph proc).isOk then
    throwError "accepted an iteration without the consuming close"

  -- The imported product nests two owners under a variant. Its trap
  -- after unpacking must settle the right-hand field first.
  for name in ["throughPair","throughBatch","settleBatch","finishPair"] do
    let some q := file.program.procs.find? (·.decl.sourceName == name) | throwError "missing aggregate worker"
    let cert ← IO.ofExcept (ViveProofs.Ownership.certifyBody file.program catalog q.decl.name)
    if name != "settleBatch" then continue
    let proc := cert.proc
    let mut tested := false
    for instr in proc.code do
      let .step (.unpack _ [_,left,right]) j _ := instr | continue
      let some (.step (.call n ts [actual] ws) y b) := proc.code[j]? | continue
      if actual != right || left == right then continue
      let wrong := proc.code.set! j (.step (.call n ts [left] ws) y b)
      if (Marked.Body.certify cert.toSelection.source (proc.withCode wrong) (some cert.graph)).isOk then
        throwError "accepted earlier owning field as the first trap finalizer argument"
      tested := true
    unless tested do throwError "missing reversed product cleanup"

  for client in ["call-returns","result-propagation"] do
    let path := "../../surface/tests/records/owned-wrappers/" ++ client ++ "/source.vive"
    let wrapper ← Coverage.loadFile path (some "../../core/std/owned_vector.vive")
    let .client catalog := wrapper.evidence | throwError "missing wrapper provider"
    discard <| IO.ofExcept (ViveProofs.Ownership.certifyBody wrapper.program catalog "run")

  let baseTicket := "../../surface/tests/resources/commit-ticket/"
  let ticket ← Coverage.loadFile (baseTicket ++ "program.vive") (some (baseTicket ++ "provider.vive"))
  let .client catalog := ticket.evidence | throwError "missing ticket provider"
  discard <| IO.ofExcept (ViveProofs.Ownership.certifyBody ticket.program catalog "run")

  -- Search opens a resident in each visit, exits with the current
  -- index, or releases it and transfers the incremented index.
  let vector ← Coverage.loadFile "../../surface/std/vector.vive" (some "../../core/std/vector_transfer.vive")
  let .client catalog := vector.evidence | throwError "missing vector provider"
  let cert ← IO.ofExcept (ViveProofs.Ownership.certifyBody vector.program catalog "find")
  let proc := cert.proc
  let mut changed := false
  for (instr,pc) in proc.code.zipIdx do
    let .step (.set index (.reg _)) j no := instr | continue
    let some (.jump dst) := proc.code[j]? | continue
    if dst ≥ pc then continue
    let wrong := proc.code.set! pc (.step (.set index (.reg index)) j no)
    if (Marked.Body.certify cert.toSelection.source (proc.withCode wrong) (some cert.graph)).isOk then
      throwError "accepted a stale lexical index at the search backedge"
    changed := true
  unless changed do throwError "missing search backedge"

  -- Retain a marked owner across an arbitrary number of iterations
  -- which contain no request or release. The endpoint spans all words.
  let file ← IO.FS.withTempDir fun dir => do
    let path := dir / "silent.vive"
    IO.FS.writeFile path "module silent_owner;
domain Count = 0..18446744073709551615;
domain Code = 0..0;
resource Numbers using release;
acquire(cap:Count)->Result[Numbers,Code] = vector_init[word];
release(take owner:Numbers)->Result[Code,Code] = vector_drop[word];
pub run(limit:Count)->Result[Count,Code] {
  using keep owner := acquire(0);
  i:Count := 0;
  while i < limit { i = i + 1; }
  if i == 1 { return Err(0); }
  done := release(owner);
  return Ok(i);
}"
    Coverage.loadFile path (some "../../core/std/owned_vector.vive")
  let .client catalog := file.evidence | throwError "missing silent loop provider"
  let owner ← IO.ofExcept (ViveProofs.Ownership.certifyBody file.program catalog "run")
  let mut testedLimit := false
  for (instr,pc) in owner.proc.code.zipIdx do
    let .step (.cmp .lt x y) a b := instr | continue
    let widened := owner.proc.code.set! pc (.step (.cmp .le x y) a b)
    if (Marked.Body.certify owner.toSelection.source (owner.proc.withCode widened) (some owner.graph)).isOk then
      throwError "accepted a changed bound in a silent loop"
    testedLimit := true
  unless testedLimit do throwError "missing implicit comparison before silent iteration"

  -- The two loops share an owner and carry its latest edited value.
  for path in ["direct/candidate.surface.vive","counted/candidate.vive"] do
    let direct ← Coverage.loadFile ("../../surface/tests/collections/" ++ path) (some "../../core/std/owned_vector.vive")
    let .client catalog := direct.evidence | throwError "missing vector ownership catalog"
    discard <| IO.ofExcept (ViveProofs.Ownership.certifyBody direct.program catalog "run")

  -- A count nested under a while and a while nested under a count
  -- use the guards and transfers of their own iteration scopes.
  let nested ← Coverage.loadFile "../../surface/tests/resources/count-iteration/additional/nested/candidate.vive"
    (some "../../surface/tests/resources/loops/provider.vive")
  let .client catalog := nested.evidence | throwError "missing nested provider"
  discard <| IO.ofExcept (ViveProofs.Ownership.certifyWorkers nested.program catalog "scan_nested" .owners)

  -- The walk shares literal inputs on early-return calls. Preserve
  -- these snapshots only on paths that can reach the backedge.
  let walk ← Coverage.loadFile "../../surface/tests/algorithms/one-head-history/source.vive"
    (some "../../core/std/owned_vector.vive")
  let .client catalog := walk.evidence | throwError "missing walk provider"
  discard <| IO.ofExcept (ViveProofs.Ownership.certifyWorkers walk.program catalog "run" .owners)

  -- The vendored Deque client holds two nested iterator loans while
  -- acquiring scratch through a helper. On Err the worker releases
  -- inner, outer and the shared parent adapter before finalizing scratch.
  let file ← IO.FS.withTempDir fun tmp => do
    IO.FS.createDir (tmp / "std")
    IO.FS.writeFile (tmp / "std/deque.vive") (← IO.FS.readFile "../../surface/std/deque.vive")
    IO.FS.writeFile (tmp / "client.vive") (← IO.FS.readFile (base ++ "deque_helpers.vive"))
    Coverage.loadFile (tmp / "client.vive") (some "../../core/std/deque_into_iter.vive")
  let .client catalog := file.evidence | throwError "missing vendored catalog"
  discard <| IO.ofExcept (ViveProofs.Ownership.certifyWorkers file.program catalog "run")
  -- The broader graph profile includes the private, unmarked step.
  discard <| IO.ofExcept (ViveProofs.Ownership.certifyWorkers file.program catalog "run" .owners)
  let .ok (some (.value step)) := catalog "step" | throwError "missing original helper"
  let .function fn := step.fn.decl.value | throwError "missing step definition"
  let decl := {step.fn.decl with value := .function {fn with body := .statements #[]}}
  let broken := Authored.value {step with fn := {step.fn with decl}}
  let wrong := {catalog with bodies := catalog.bodies.insert "step" (Thunk.pure (.ok (some broken)))}
  if (ViveProofs.Ownership.certifyWorkers file.program wrong "run" .owners).isOk then
    throwError "accepted changed unmarked private helper"
  discard <| IO.ofExcept (ViveProofs.Ownership.certifyWorkers file.program wrong "run")

  -- A successful iterator step copies a word from the provider's
  -- element reference and retires the reference before publication.
  let copy ← IO.ofExcept (ViveProofs.Ownership.certifyBody file.program catalog "step")
  let mut testedCopy := false
  for (instr,pc) in copy.proc.code.zipIdx do
    let .step op next _ := instr | continue
    if (Marked.releaseAt copy.proc op).isNone then continue
    let code := copy.proc.code.set! pc (.jump next)
    if (Marked.Body.certify copy.toSelection.source (copy.proc.withCode code) (some copy.graph)).isOk then
      throwError "accepted publication with an active element reference"
    testedCopy := true
  unless testedCopy do throwError "missing element release"
  let worker ← IO.ofExcept (ViveProofs.Ownership.certifyBody file.program catalog "inspect")
  let source := worker.toSelection.source
  let proc := worker.proc
  let test := fun (code : Array Instr) => (Marked.Body.certify source (proc.withCode code) (some worker.graph)).isOk
  unless test proc.code do throwError "unchanged frame failed validation"
  let mut tested := false
  for (instr,i) in proc.code.zipIdx do
    let .step (.drop inner) j a := instr | continue
    let some (.step (.drop outer) k b) := proc.code[j]? | continue
    let some (.step (.drop parent) l c) := proc.code[k]? | continue
    let some (.step call y n) := proc.code[l]? | continue
    unless call matches .call .. do continue
    let wrong := (proc.code.set! i (.step (.drop outer) j a)).set! j (.step (.drop inner) k b)
    if test wrong then throwError "accepted outer-before-inner loan release"
    let wrong := (proc.code.set! k (.step call l c)).set! l (.step (.drop parent) y n)
    if test wrong then throwError "accepted owner finalization before parent adapter release"
    tested := true
  unless tested do throwError "expected the nested release sequence on failure"

  -- An unmarked client handles both exits explicitly. Its returned
  -- report combines the operation and cleanup outcomes in separate arms.
  let path := "../../surface/tests/resources/owned/direct.vive"
  let provider := "../../surface/tests/resources/exit-policy-foreign.vive"
  let client ← Coverage.loadFile path (some provider)
  let .client catalog := client.evidence | throwError "missing direct catalog"
  let c ← IO.ofExcept (ViveProofs.Ownership.certifyBody client.program catalog "run")
  let source := c.toSelection.source
  unless Marked.count source == 0 && Marked.involves source do throwError "expected an unmarked owner"
  -- A different nominal type can have the same physical carrier and
  -- terminal. It still cannot be passed as the declared owner.
  let some sig := source.types.signatures["read_resource"]? | throwError "missing edit operation"
  let sig := {sig with params := sig.params.set! 0 (sig.params[0]!.1,.named "Other")}
  let types := {source.types with resources := source.types.resources.insert "Other" (some "finish_resource"),
                                  signatures := source.types.signatures.insert "read_resource" sig}
  if (Marked.Body.certify {source with types} c.proc (some c.graph)).isOk then
    throwError "accepted a different nominal type with the same finalizer"

  -- The outer map owners and the nested resident projections return
  -- a tagged aggregate with an inactive lane on the absent branch.
  let path := "../../surface/tests/modules/composition/resident.vive"
  let provider := "../../surface/tests/modules/composition/resident-provider.vive"
  let client ← Coverage.loadFile path (some provider)
  let .client catalog := client.evidence | throwError "missing resident map catalog"
  for name in ["run","inspect"] do
    let some proc := client.program.procs.find? (·.decl.sourceName == name) | throwError "missing {name}"
    discard <| IO.ofExcept (ViveProofs.Ownership.certifyBody client.program catalog proc.decl.name)

  -- A represented Result can pass through a helper and be returned
  -- unchanged without opening its tag.
  let path := "../../surface/tests/resources/helpers/program.vive"
  let client ← Coverage.loadFile path (some "../../surface/tests/resources/owned/library.vive")
  let .client catalog := client.evidence | throwError "missing relay catalog"
  discard <| IO.ofExcept (ViveProofs.Ownership.certifyBody client.program catalog "relay")

run_cmd do
  -- Each match settles all locals before the next acquisition. A
  -- single phase per statement checks both replies at every join.
  let baseLarge := "../../surface/tests/temporary-words/slot-budget/peer/"
  let large ← Coverage.loadFile (baseLarge ++ "retained-16.vive") (some (baseLarge ++ "provider.vive"))
  let .client catalog := large.evidence | throwError "missing repeated provider"
  let proof ← IO.ofExcept (ViveProofs.Ownership.certifyWorkers large.program catalog "run" .owners)
  let result := Marked.Graph.scan catalog proof.named proof.graph .owners
  unless result.workers.any (·.method == some "series") do throwError "missing independent join proofs"
  let .ok (some (.value src)) := Whole.read catalog proof.named proof.proc.decl.name | throwError "missing input"
  let source := Marked.selectProviders proof.named src
  let (target,_,_) ← IO.ofExcept (Marked.provider source "acquire")
  let a :: b :: _ := Marked.Series.joins proof.proc target | throwError "missing recurrent acquisitions"
  let skip := proof.proc.withCode (proof.proc.code.set! a (.jump b))
  if (Marked.Series.certify source skip (some proof.graph)).isOk then
    throwError "accepted a skipped acquisition and settlement"

  -- A captured slice spans a call which consumes the box to
  -- calculate the next index. The earlier subscript can fail first.
  let dir := "../../surface/tests/modules/composition/"
  let host ← Coverage.loadFile (dir ++ "capture.vive") (some (dir ++ "host-provider.vive"))
  let .client cat := host.evidence | throwError "missing host source"
  discard <| IO.ofExcept (ViveProofs.Ownership.certifyWorkers host.program cat "run" .owners)
  let captured ← IO.ofExcept (ViveProofs.Ownership.certifyBody host.program cat "select")
  let mut count := 0
  for (instr,pc) in captured.proc.code.zipIdx do
    let .step (.host (.get dst src _)) y n := instr | continue
    count := count+1
    let wrong := captured.proc.withCode (captured.proc.code.set! pc (.step (.host (.get dst src (.lit 7))) y n))
    if (Marked.Body.certify captured.source wrong (some captured.graph)).isOk then
      throwError "accepted a different host subscript across a consuming call"
  unless count == 2 do throwError "missing nested host projections"

  -- A refutable binding names the second constructor of choices.Read.
  let guardSource := "../../surface/tests/pattern-scope-composition/sources/modules/entry.vive"
  let guardProvider := "../../surface/tests/resources/count-iteration/preserved/provider.vive"
  let files ← Coverage.loadFile guardSource (some guardProvider)
  let .client catalog := files.evidence | throwError "missing guard catalog"
  let some target := files.program.procs.find? (·.decl.sourceName == "guard") | throwError "missing guard worker"
  let check ← IO.ofExcept (ViveProofs.Ownership.certifyBody files.program catalog target.decl.name)
  let cases_ := check.source.types.alternatives (.named "choices.Read")
  unless cases_.map (·.1) == #["No","Yes"] do throwError "unexpected constructor order"
  let mut found := false
  for (instr,pc) in check.proc.code.zipIdx do
    let .step (.cmp .eq test (.lit 1)) y n := instr | continue
    found := true
    let wrong := check.proc.withCode (check.proc.code.set! pc (.step (.cmp .eq test (.lit 0)) y n))
    if (Marked.Body.certify check.source wrong (some check.graph)).isOk then
      throwError "accepted No in the successful Yes binding"
  unless found do throwError "missing Yes tag comparison"

