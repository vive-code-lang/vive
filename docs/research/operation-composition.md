# Composing a complete operation without erasing its outcomes

Status: D60/C59 qualifies one composed private lexical Surface client through
normal tools, checked Core, Reference and native execution. It handles distinct
frames with static continuations; it does not store them in a general sum.
The earlier source-boundary refusals below remain historical controls, and their
unchanged source still refuses.
This extends the [owned-read contract](operation-contracts.md) and
[reviewed callable boundary](operation-source-boundary.md). It does not replace
their histories, weaken the other resource profiles or reopen SSH as the sole
resource example.

The qualified Surface experiments can consume a target receipt and return backing
with a late-ack duty, or settle a late acknowledgement and recycle its identity.
A useful caller also needs to compose these steps while preserving each possible
outcome. A smaller source fragment is insufficient if joining it to the next
fragment requires an uncounted Core adapter.

## First complete client

Inputs are one exact slot view, a `Read<Both>` duty, one target receipt and one
independently supplied acknowledgement receipt. The client tries target
completion, then acknowledgement, then identity reuse. Its policy returns the
backing to its caller after target completion; it does not silently discard data.

| Observed path | Live obligations returned to the caller | Backing access | Identity |
| --- | --- | --- | --- |
| Target receipt is stale | `Read<Both>` and the unused acknowledgement receipt | Still inside the pending operation | Not reusable |
| Target matches; acknowledgement is stale | Returned backing and `LateAck` | Caller may use the returned backing | Still awaiting acknowledgement |
| Both receipts match; generation has room | Returned backing and `Ready` | Caller owns the backing | Reusable at the next generation |
| Both match; generation is exhausted | Returned backing | Caller owns the backing | Retired, never wrapped |

The exact slot view remains live on every path. A consumed receipt is not the
same thing as a discharged operation duty. Keep the original target/ack ordering,
stale-event and allocation-denial mutation controls when this client is lowered.
Use the scripted Core fixture's full-word generation bound for this source
holdout; the earlier correlated-tag model deliberately has a different bound.

## Two current boundaries

1. **Later inputs:** the current private tree derives its incoming frame from the
   initial provider operation. That operation has no acknowledgement input, so a
   separately supplied later receipt cannot be invented by a nested call. A
   test-only checked wrapper can expose the missing incoming role, but its source
   and context must be charged to both alternatives. It is not a free prelude.
2. **Heterogeneous outcomes:** even with that wrapper, the nested paths above do
   not have one identical outer success frame. Current nested returns retain the
   initial outcome and require complete live membership at every leaf. Mapping
   all four outcomes to one word would lose resource custody. Dropping `LateAck`
   or pending reads is not an available repair.

These are intended refusals of the present profile, not reasons to weaken its
checker. The [frozen source cases](../../surface/tests/operations/whole_read/cases.json)
separate the missing-input boundary from the unequal-frame boundary. At matching
source/tools `a99a3189`, four actual provider queries through both engines preserve
both intended source refusals. The checked wrapper adds only the extra retained
acknowledgement input; it does not make unequal terminal frames acceptable.
The [retained report](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/operation-composition-boundaries.json) is boundary
evidence only. None of the four desired whole-client outcomes has been executed
through this proposed Surface client.

The replay at `ad5db659` retains the same queries and refusals, and adds
[source-located frame details](results/operation-frame-diagnostics.json): the
earlier return retains `next:Ready@slot`, while the retirement return does not.
The diagnostic identifies both locations and the differing typed obligations;
it does not recommend dropping a duty. This is experimental repair context, not
evidence of lower agent cost or a newly supported outcome representation.

Normal public-tool replay at `4ae2c4a5` now preserves these same two refusals in
both query engines. Its [command receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/operation-composition-public-boundaries.json)
exercise the actual CLI; they are not an internal parser substitute. The
independent client below solves the execution problem by keeping stages explicit,
without pretending that this rejected source has become supported.

## Executed staged clients

The [eight-case staged corpus](../../surface/tests/operations/whole_read/staged/README.md)
adds zero, the last reusable generation and stale receipts at the maximum
generation to the four original outcomes. Expectations were frozen before its
driver. An independent hand-Core client at `e9a4ddda` and the same driver using
three normal-tool Surface forwarding units at `c9c6c975` each retain eight
Reference/48 native observations plus 16/48 policy-control observations. They
agree on path, backing contents, identity generation and unused acknowledgement.
Native allocation denial preserves output sentinels. All ordinary paths release
the single original allocation exactly once, after observing their live frame.
Three ownership misuses reject at both Core checking and native export.

Core independently authored a
[four-continuation control](../../core/bench/resource/read-continuations/README.md),
published at `1aace7b9`. Its client dispatches to separate statically named caller
procedures for pending, late-ack, reusable and retired states. Those procedures
consume their distinct obligations before their scalar observations join. A
Lean observer reads the actual incoming live slots before cleanup. Its
`Retained.enter` and `Retained.resume` lemmas witness that an actual checked call
preserves a caller slot excluded from its arguments, across entry and ordinary
return. They use `propext` and `Quot.sound`; they are not native refinement or
physical completion proofs.

After merging checker/native work through `fe576dfb`, fresh tools at `3ac27ee9`
pass both staged routes, all eleven normal nested receivers and the two original
source refusals. Their [lossless replay](results/operation-stages-reconciled.json)
changes only revision pins. A separate [local Core replay](results/core-read-continuations-replayed.json)
passes 20 ordinary and 20 allocation-denied inputs in Reference, Clang 18 `-O2`
and fatal ASan/UBSan, including live frame observations and three misuse refusals.
Earlier reports keep their own pins and are not relabeled as these new runs.

This establishes a useful implementation direction: immediate branch handling
can preserve distinct resource frames without storing them in a general sum.
It does not yet establish concise whole-client Surface syntax. The current
Surface-unit route still needs the complete Core caller and adapters; count
them, shared handlers and context before claiming a source or task-cost saving.
Both receipts are supplied at this client's entry. An acknowledgement that
arrives later still requires a later invocation with retained state.

## Complete staged source cost

The [clean source inventory](results/staged-operation-source-counts.json) at
`337b9aee` counts the actually qualified `3ac27ee9` artifacts. The three Surface
declarations cost only 38 tokens, but they still need the Core adapters and
driver. Counting those gives **1,112 / 1,108** Surface-route tokens versus
**1,071 / 1,067** for the existing Core control (`cl100k` / `o200k`): about 3.8%
more. The same selected three-operation context adds 956 / 966 to both sides.
Provider, observer, oracle and generated-unit costs are disclosed separately;
all listed source plus selected context totals 4,954 / 4,939 versus 4,913 / 4,898.

This control is useful integration evidence, not an efficiency win or a claim
to be the shortest possible Core client. It identifies the next concrete work:
remove the authored caller glue through checked Surface composition. Retain the
distinct frames and observations while doing so. A short forwarding declaration
alone cannot meet the minimum gate. Source maps, retrieval envelopes, teaching,
repairs and actual agent usage remain outside this offline count.

## Qualified internal lexical plan

The next [explicit-input plan](../../surface/tests/operations/whole_read/lexical/README.md)
now emits one private client that calls the four static handlers. A declared
extra `ack` selects the incoming type of checked `late_ack.notice` and binds it
to the original exact root. This is a caller input, not a receipt constructor.
The planner preserves it across calls that do not take it. Each handler's
success/refusal transfers its complete frame before an explicit outer return.

At `3ae896b7`, actual provider queries, Core admission, Reference traces and
Clang 18 `-O0`, `-O2` and fatal sanitizers qualify this plan against Core's
independent client. The 40-input matrix repeats across eight variants: the
independent control, generated baseline, four forced handler refusals and two
wrong-policy controls. The [record](results/operation-lexical-plan.json) retains
320 Reference and 960 native observations. Live handler-entry frames are observed
before cleanup; allocation denial preserves output sentinels. Twelve frozen
input/ownership misuses and a changed-provider type remain rejected by the
internal planner. Existing public source, generation and forced-exit receivers
have a separate [unchanged replay](results/operation-lexical-public-regression.json).

This removes the three staged forwarding units in the internal representation.
The test-entry wrapper remains counted work. It establishes neither a
compact-source ratio nor a public grammar feature.

## Parsed lexical source controls

The [source experiment](../../surface/tests/operations/whole_read/lexical/source/README.md)
now parses explicit checked-formal selectors, either with terminal handler
forwarding or full explicit exits. It uses no synthetic provider, hidden wrapper
or stored runtime continuation. Unconstrained incoming-name inference is deferred
following the documented bounded Opus review. Resolved call context exposes each
formal-to-local binding and ambient duty, including dependencies that could change
while the outer resource types stay identical.

Both source forms execute at matching source/tools `8f295bcf`. Each has 320
Reference/960 native observations across the same eight variants and 40 inputs;
these are finite repeated observations, not additional general guarantees.
The [selector receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/operation-lexical-source-selector.json) retain
the actual queries, checks, live-handler traces, Clang builds and native output.
The [explicit-exit replay](results/operation-lexical-source-explicit.json) retains
the lossless source-map differences; all eight emitted C files match exactly.
Normal CLI admission still rejects both spellings. The source experiment keeps
explicit outer outcomes separate from existing public initial-outcome returns.

Actual same-path provider edits now qualify at `bdee9a0e`, through both query
engines. The [nine cases](../../surface/tests/operations/whole_read/lexical/source/edits/README.md)
retain 280 Reference/840 native observations and two required source refusals.
Fresh reordering and explicit rename repair preserve the original behavior.
Stale Core and a source-level same-type output swap still admit but return wrong
words. A new ambient input appears in dependency context despite unchanged outer
types. An unhandled retained buffer refuses; an explicit second handler can take
that buffer, with both actual entries observed. These checks distinguish custody,
bindings and application values rather than treating one as evidence of another.

The [first complete lexical inventory](results/lexical-operation-source-counts.json)
counts the 72-token selector and 140-token explicit-exit source on both tokenizers.
The retained adapter adds 101 tokens. Against the existing independent Core
client, selector plus adapter costs 173 versus 264/268 tokens. Including actual
handlers and entry code gives 1,357/1,353 versus 1,448; equal selected context
reduces the saving to about 3%. Retrieving the full Surface resolved contract
adds another 1,918/1,903 tokens and makes that disclosed route more expensive.
These are offline inventory scenarios, not actual whole-agent usage.

The first direct-entry attempt correctly refused a cross-module private call.
The [revised direct control](../../surface/tests/operations/whole_read/lexical/direct/README.md)
colocates the test entry with the generated private client, preserving visibility.
It adds no public connector. Both spellings and an independently authored concise
fixed-zero Core client each pass 320 Reference/960 native observations at
`4f507b85`. The original cross-module failures are retained separately.

The [new inventory](results/direct-lexical-source-counts.json) removes the adapter
and charges each actual entry. The selector costs 72 tokens versus 191 Core
tokens on both tokenizers: 2.65x for this client. Complete authored source costs
1,239/1,235 versus 1,368/1,364, about 9.4% less; equal selected context leaves
about 4% savings. The compact Core control is a stronger matched comparator,
not a claim of the smallest possible Core program. Full resolved-context
retrieval still adds cost. The aggregate and whole-agent minimum remain unmet.

Shared handler source and context dominate even after adapter removal. The
[recursive-row screen](../../surface/authoring/operations/CONTEXT.md#recursive-row-screen)
now preserves every recorded fact and order while saving 23–25% of declaration
context and 33% of expanded Surface context, including its decoding legend.
Core receives the same declaration compression. Complete source plus equal
context still saves only about 4.6%; optional full binding retrieval costs more.
This is an offline encoding, not a public format or measured agent success.
Next review ordinary lexical module admission and broader checked composition;
do not hide shared implementation cost or assume free reuse to pass a gate.

## Public lexical admission

The [D60 profile](../../surface/tests/operations/whole_read/lexical/ADMISSION.md)
admits explicit incoming-role selectors and terminal handler forwarding in one
private standalone unit. Matching `bb7619c0` tools retain 54 public-tool receipts,
two 320 Reference/960 native matrices, and 280/840 provider-edit observations
plus two required source refusals. Fresh `462e9907` tools reproduce these after
incoming Core changes. The [qualification](../spec/results/lexical-public/runtime.json)
and [reconciliation](../spec/results/lexical-public/reconciled.json) retain both pins.

Handlers settle each selected frame before ordinary observations rejoin. The
selector cannot mint or authenticate a receipt; untouched duties remain live
across calls. Existing initial-outcome returns, private-import restrictions and
unsupported host routes remain unchanged. Typed provider admission still does
not establish behavior freshness: re-query and regenerate after edits. The
cost screens above remain offline measurements with open whole-agent gates.

The next distinct problem is [returning and storing owning alternatives](stored-resource-outcomes.md).
Core provides a two-buffer library and a separately modeled inline prototype.
Neither changes D60 into a stored-sum implementation. Freeze identity, root,
allocation-refusal and hidden-arm fault cases before choosing that syntax.

## Retained design questions

- Compare explicit outer incoming roles inferred from checked uses with a typed
  boundary. A misspelled local must not silently create an extra caller input.
  Every unused incoming duty must survive the appropriate refusal path.
- Compare ephemeral linear alternatives with continuation regions. Each outcome
  must carry its own complete roles, exact anchors and transfer obligations.
  Neither a copyable scalar sum nor a boolean status is a substitute.
  A lexical continuation could be expanded into a caller's checked graph without
  storing a linear sum, but this is a hypothesis: quantify code duplication,
  recursion/module restrictions and complete caller obligations before adopting it.
- Use the independently checked static-continuation control as the next baseline.
  Keep ordinary two-exit calls, separate System models and fork studies distinct;
  their success does not grant an arbitrary multi-exit ABI or captured region.
- First qualify a concise, independently authored Core control and the actual
  Surface-to-Core path. Include all wrappers, dispatch, helpers, result handling,
  source maps and context in both counts. Compare retained deployment bytes and
  compiler work if a representation adds tags, closures or duplicated bodies.
- Preserve refusal, generation exhaustion, duplicate/stale receipts and early
  reuse counterexamples. A positive path must also demonstrate progress; rejecting
  every operation is not success. Physical I/O and quiescence remain adapter work.

This is S1/S5 follow-up, with S3 token and reliability gates still open. D58/C57
bounded nesting and D60/C59 lexical handlers have separate qualification. The
stored-owner research adds no runtime or Core implementation change. The paired
public specs remain the authority.
