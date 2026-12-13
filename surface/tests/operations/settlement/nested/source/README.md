# Nested source experiment

This record describes pre-1.0 experiments. See the [typed settlement client and replay](../../README.md) for current instructions.

These files are **experimental source candidates**. An isolated parser and
fresh-metadata elaborator live in `surface/compiler/operation_source.py`. They are not accepted by
the public Surface loader and do not change D55. The independent Core clients,
generation observer, forced refusals, ambient-duty cases and provider-edit
receipts are prerequisites for testing their eventual translation.

The experiment compares complete explicit bindings with checked role selection.
Both use the same complete provider declarations and preserve every obligation.
This is source shorthand for a private frame, not a stored callback or runtime
lookup. It is not a claim of a previously unknown language mechanism.

The [named-result candidate](named/README.md) repairs the later-discovered
return compatibility conflict. It is the current isolated parser default; the
qualified positional sources below require explicit `positional-control` mode.
Their retained counts and native reports keep their original revisions.

## Original positional candidate rules

* One standalone private declaration starts with a checked public operation.
  Initial entry roles come from that operation. The first probe has no initial
  word bindings; broader literal specialization remains a separate extension.
* A nested call binds its exact root implicitly. An explicit `formal:local`
  binding may disambiguate another role. An omitted incoming role requires
  exactly one live slot with the same closed type and exact anchor. Names do
  not break ties. A missing or ambiguous role is a diagnostic, not a guess.
* Omitted outgoing roles use their provider names with fixed frame types and
  anchors. A collision or occupied output requires an explicit repair. Newly
  added outputs remain live obligations; they cannot disappear to save tokens.
* A nested call terminates its sequence and requires success/refusal bodies.
  `both` is an explicit instruction to run the same continuation after either
  ordinary outcome. It is allowed only for identical complete post-call live
  frames. Equal exit masks alone never silently discard the outcome.
* The initial operation's omitted branch forwards its complete exit by identity,
  matching the existing private continuation model. A `return` inside a nested
  body keeps the initial branch's outer exit: handling an inner refusal does
  not automatically make the whole caller refuse.
* Raw unsigned literals keep the authored 0..4294967295 bound. A returned word
  read from a provider retains all 64 bits. Neither gains arithmetic, domain
  conversion or a new host transport through this experiment.

## Result order before spelling

The internal planner now supports a declared, initially vacant word-result
frame (`bf756094`). Result positions are fixed before traversing branch bodies. Word returns
initialize or transfer into those slots; they must not inherit the order in which
a provider happened to introduce locals. No dummy initialization is inserted
merely to control ABI order. Every leaf still has to account for every live duty.

The generation candidate tests `(1, value)` against `(0, 0)` and the unchanged
three-word observer. The source declaration itself has two word results; the
driver's separate stale-ack observation is the third. Opaque roles remain explicit
named obligations and cannot be converted to word results or implicitly disposed.

The frozen `result-frames.json` predates that implementation. Matching source
and Core tools at `bf756094` pass eight Reference/48 native observations and all
24/24 deliberately incorrect policy observations. The results match the original
independent generation receiver, including full-width values and allocation
refusal. The retained report is
`docs/spec/results/surface-operation-result-frames.json`. This qualifies the
internal plan prerequisite. Matching source/tools `e324a7c3` then qualified all
three parsed source candidates: inferred and explicit each pass six Reference/36
native observations plus 12/12 policy observations; generation passes eight/48
plus 24/24. All normalized command and observation receipts are identical to the
independent retained controls; the lossless replay is recorded in
`docs/spec/results/surface-nested-source-runtime.json`. This does not admit the
syntax through the public loader. The full unit suite at that revision passed
489 tests.

Thirty source refusals and five metadata holdouts were frozen at `a0e89d87`
before implementing the parser. Parsing is independent of provider queries;
elaboration uses supplied fresh metadata and maps errors and emitted Core back
to the actual nested source action. Authored and expanded continuations each
have a 256-action limit, so sharing a `both` body cannot create an unbounded
expansion. Reuse the original
behavior receivers and all policy controls before considering public admission.

No paired admission contract changes in this experiment: the public loader
continues rejecting the candidate files. Surface received the paired spec paths after Core D56/C55; the companion
stays compatible through unchanged public lowering.

## Actual provider edits

The additional `provider-edits.json` corpus was frozen at `d8b55497`. Source and
tools `21055519` then passed 24 real query/check receipts and eight source refusals
through both query engines. The provider path stays fixed while an output is
added, a formal is renamed, an exit retains another duty and an ambiguous
two-duty entry is introduced. Explicit source repairs pass ordinary Core
admission; a stale emitted caller and invalid provider fail. The ambiguity
wrapper receives both duties from its caller and creates neither.

Run `edits.py` with `--lake`, `--core-tools-built-from` and a fresh `--artifacts`
directory. The report is `docs/spec/results/surface-nested-source-edits.json`;
the validator rejects lost queries, wrong locations, changed nominal authority,
stale masks and forged public/native claims. These are source-admission checks,
separate from the earlier native behavior runs.

## Ambient duties and real refusal exits

Frozen source cases `f5f7cc51` precede the source receiver extension. Matching
source/tools `3cbda2fd` pass 30 Reference/180 native observations across four
actual provider-refusal profiles, plus 14/14 wrong-source-policy observations.
Fatal ASan/UBSan, explicit leak detection and real allocation denial are included.
The original input cases and wrong-policy difference sets remain unchanged.
Run `../continuations.py --source` with the usual tool/artifact arguments; the
report is `docs/spec/results/surface-nested-source-refusals.json`.

At the same revision, `ambient.vive` passes six Reference/36 native and 12/12
policy observations for both successful and genuinely refusing read-only helper
calls. The Settled duty stays live across that helper and is consumed only by
recycle. These normalized replays extend `surface-nested-source-runtime.json`;
the only changed command fields are the generated C byte counts. They retain
the complete original observations and queries. No physical event-completion,
public source admission or general resource-proof claim follows.

Count both alternatives against the already qualified concise Core clients with
the same provider/helper context. Include the test-only observer when charging
the generation example. Token counts of uncompiled candidates are design screens,
not measured authoring success or satisfaction of the minimum whole-agent gate.
The paid authoring cohort remains stopped.

The [qualified accounting](../../../../../authoring/operations/SETTLEMENT.md)
records 42/103, 53/103, 57/134 and 56/124 Surface/Core client tokens for inferred,
explicit, generation and ambient forms on both encodings. The provider and
selected-context subtotals show substantially smaller gains. These are finite
development diagnostics; the aggregate and whole-agent gates remain open.
