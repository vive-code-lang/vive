# Private owned custody inspection

This private Python interface retired with the draft statement collector.
Use [checked reader inspection](../custody/README.md) to see live places
and exit obligations in current source. The historical interface joined
captured worker evidence to an earlier Surface check. Its
[implementation](https://github.com/vive-code-lang/vive/blob/6ca5960d058167bbb29429ef31ee6636d33217d8/surface/tools/custody_inspection.py),
[inspection checks](https://github.com/vive-code-lang/vive/blob/6ca5960d058167bbb29429ef31ee6636d33217d8/surface/tests/component/test_custody_inspection.py)
and [evidence checks](https://github.com/vive-code-lang/vive/blob/6ca5960d058167bbb29429ef31ee6636d33217d8/surface/tests/component/test_custody_evidence.py)
are available together at the original revision. Use that revision for
the commands below.

## Earlier protocol

`surface.tools.custody_inspection.inspect_owned` joins ordinary whole-Source
checking to the existing owned provider, fixed worker transport and complete
success-frame consumer. It is an internal API. No CLI option, public reply field,
inspection basis or edit precondition is introduced. Existing `inspect`, `apply`
and `--expect` keep their behavior.

## Input and execution contract

The caller supplies an already-owned `Selection`, a caller-owned `SealedQuery`
and frozen `WorkerSelection` data: four absolute paths, integer optimization mode
0 or 1, and immutable complete expected header/producer JSON. These carriers do
not approve their own producer, interpreter, runtime, source or Git environment.
The caller retains the query lifetime. No Lake, source-only, alternate-worker or
callback fallback exists.

The sequence is:

1. Validate the selector and prepare the complete ordinary Source graph and
   selected body before querying the provider. The legacy preparation rule
   rejects absent or prototype-only entries here.
2. Match the owned parent query's artifact and owner-record identities to the
   separately selected producer. Capture host provider observation I0.
3. Check the whole Source and derive context from that same Checked model.
   An ordinary Source error finishes provider/source freshness and returns the
   unchanged failed legacy reply, with no facts, object observation or worker.
4. After success, require the selected private authored root function, its exact
   ordinal including declarations, and its original name span. The worker owns
   bounded origin-profile admission; this join adds no second ownership solver.
5. Observe Git identities for already-owned ordered Source/provider bytes and
   the complete interface. Construct expected dependencies before the worker
   runs. Prepare the fixed stdin transport and receive the complete bounded
   success frame before admitting its facts.
6. Freeze the already-owned Source/provider/interface bytes, complete legacy
   reply and selected metadata, and exact admitted worker stdout into immutable
   historical evidence. This adds no reads, queries or object-ID computation.
7. Refresh through the same host provider session. Compare the complete I0/I1
   interfaces even if aggregate source revisions match, then require the Source
   graph and original requested entry edge to remain current. Only then return.

A worker protocol failure keeps its original `ObservationError` and exact raw
result, request and stdin. Transport errors retain their first cause. Neither
becomes an invented stale-source diagnostic. No I1 is required after a worker
failure because no inspection or facts return. A final provider error precedes
a simultaneously stale Source, matching ordinary final-check ordering.

Successful `JoinedInspection.evidence` contains the existing `DependencyObjects`,
canonical complete observation JSON and exact worker stdout. Its observation
property returns a fresh decoded value. Mutating the legacy dictionaries or
process result cannot replace that baseline. Failed Source inspections retain
`evidence=None`; final freshness failures return no successful evidence.

The observation instant remains the completed final checks. Later evidence reads
are historical: they neither reread files nor establish currentness, edit
permission or producer approval. Directly constructing either data class grants
none of those properties. No live graph, checker, query or callback is retained
in the new evidence payload. The original six return fields remain available.

## Independent behavior checks

[CASES.md](CASES.md) is the unchanged pre-implementation case record; its unrun
wording describes the moment it was frozen. The later source review clarified
case 4: existing preparation already rejects an absent or prototype-only entry
before provider capture. Private/public and exact ordinal/span checks still occur
after whole-Source success. No expected output was changed to accept the code.

The eleven component methods use actual host Graph checking and same-model
context, with simulated provider observations, Git-object responses and worker
transport. They cover success, Source-error priority, entry association, complete
metadata and row order, query identity, interface drift, late file/alias mutation,
raw failures, final-error precedence and legacy dictionary equality.

```sh
.venv/bin/python -B -m unittest surface.tests.component.test_custody_inspection
.venv/bin/python -O -B -m unittest surface.tests.component.test_custody_inspection
.venv/bin/python -B -m unittest surface.tests.component.test_custody_evidence
.venv/bin/python -O -B -m unittest surface.tests.component.test_custody_evidence
```

The original reviewed draft and maintained placement pass all eleven methods in
both modes. The affected component group passes 163 methods per mode. These are
component controls with simulated external work, not a real full-flow host join,
new Source/native qualification or an agent-cost result. The separate
[runner success gate](../custody-runner/summary.json) remains complete and does
not need replay.

Eight additional [preplanned evidence controls](EVIDENCE-CASES.md) pass in both
modes: full byte/metadata retention, Unicode and CRLF codepoint offsets, mutable
carrier isolation, retrieval without I/O, failed-Source suppression, original
final-error precedence, exact work counts and legacy behavior. The first private
run passed eighteen of nineteen methods; its Unicode fixture used unsupported
`#` Source comment syntax. Replacing only that marker with `//` made all nineteen
pass, with the original eleven expectations unchanged. The byte-identical
implementation required no correction. These are simulated-external-work
component checks, not another real producer qualification.
The maintained evidence placement also passes all nineteen standalone methods
per mode with zero guarded process/network/signal/thread effects. A focused
regression run across eleven inspection, provider, dependency, observation,
selection, editing and context modules passes 118 methods per mode. Discovery
selects only the eight new methods from their module; it does not double-count
the inherited eleven.

## Compatibility and remaining work

VC-015, VC-018 and VC-020 retain their meaning in both paired specifications and
the shared manifest: Source checking, original diagnostics, Core admission and
public tool/ABI contracts are unchanged. This internal orchestration selects no
new supported language profile or public custody authority. The Core source lock,
grammar and generated readers therefore require no semantic update.

The separately selected [real host join](../custody-owned-join/summary.json) and
its retained evidence are complete; they predate the additive evidence carrier.
Do not replay that gate or claim it exercised the new carrier. Next qualify
bounded complete-evidence storage, compact presentation and historical retrieval.
Public exposure needs a reviewed paired-spec/tool contract and response budget.
Live failure loaded policies, nested-query cancellation and complete
failure-inclusive minimum-2x agent costs remain open. The
[nested-query research](../../../../docs/research/async-operation-contracts.md#nested-requests-parent-exit-does-not-settle-child-work)
explains why outer worker-group cleanup does not establish query-tree settlement.
