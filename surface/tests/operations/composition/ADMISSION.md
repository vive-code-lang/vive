# Private operation continuations

This is a pre-1.0 admission record. See the [current client and replay](README.md).

D54/C53 admits this bounded profile through the public Surface loader. The
source and runtime qualification use committed source and matching Core tools at
`54450d13`. The earlier probes retain their original evidence and limitations.

## Source choice

The **direct-continuation** form is admitted. The explicit `ok`/`err` form remains
an experimental control, without a second equivalent public spelling.

```vive
module completion;
finish = core.target_first(value:0) {
  observed := 777;
  exchange(data, 0, observed) else {}
  drop(data);
  return (observed, late);
}
```

The body immediately following the selected operation handles its ordinary
success. An optional `else` body handles ordinary refusal. Either omitted body
forwards its entire exit by identity. A written body must return every remaining
non-root role; an empty written body rejects. The exact root is retained
implicitly. The closing brace terminates the declaration, as for ordinary
function bodies. This is a private caller with derived slots, not a stored
callback, product, exception handler or new outcome transport.

## Checked contract

[S-OWNER-009](../../../spec/SPEC.md#s-owner-009) extends S-OWNER-008, preserving its
actual provider query, exact retained root, closed opaque nominal arguments,
private-only transport, literal binding restrictions and reserved-name checks.
The profile admits one private body declaration in a standalone module: no imports,
local types, ordinary functions, mixed declarations or public body export.
An explicit Surface import named `core` must retain its existing resolution;
it must not activate this provider-body profile or silently discard a body.

Actions are local raw-word initialization with `:=`, word-buffer exchange
with an explicit empty refusal block, explicit disposal of a live word/buffer,
and return of named live roles. All authored word positions remain literals in
0..4294967295, including indices. An observed word can contain all 64 bits, but
has no Surface arithmetic, comparison, numeric annotation or implicit narrowing.
Provider roles and hidden bound operands cannot be shadowed by local declarations.
Opaque duties and the root do not acquire a disposer.

Every branch elaborates to the existing complete plan, then ordinary Core
admission. Keep return-list membership independent from positional formal order:
incoming provider roles, body-local outputs by first initialization, remaining
provider outputs. Preserve exact anchor identity, ordinary refusal, explicit
exchange-refusal policy and all non-disposable obligations. Synthesize no trap,
pending finalizer, cancellation, wait, host grant or runtime allocation.

Source/token/generated-work budgets still apply. The public path checks the
256-slot bound on the entire emitted frame, including hidden literal slots and
locals, rather than only counting visible result roles. The separate 256-action
bound includes synthesized identity returns; it is not a substitute for this check.

## Public-tool integration

- The parser separates `parse_branches` from checked-provider `elaborate`.
  Parsing needs no provider and stops at the declaration boundary; elaboration
  builds fresh lexical views and adds omitted exits without mutating the syntax.
  The ordinary parser uses this split before applying the bounded admission rules.
  Re-elaboration tests cover new duties on both exits and provider/local name
  collisions; parsed syntax is never authority to reuse an earlier contract.
- The module checker and private-unit dispatcher retain stale
  source checks, import precedence and all old forwarding-only behavior.
- `check`, `emit-core-unit` and private authoring context identify this profile.
  `api` exposes no private entry; requesting that entry, standalone execution and
  native owning export reject. Bodies are not reported as static aliases.
- Every context format returns complete ordered roles, types, anchors and both
  exit sets, distinguishing written and identity-forwarded exits. Source maps
  retain explicit action locations and the declaration for generated forwarding.
- The provider-query freshness boundary remains explicit: a source revision alone
  does not bind an independently changed provider or compiler.

These changes affect the Surface loader/context, not Core semantics or ownership
rules. Both specs, grammar and VC-004/005/011/012/013 mappings record this boundary.
The reviewed Core source inventory stays at `9d34bbe4`; D53 contraction is preserved.

## Reproduce the public checks

Use a clean committed checkout and matching Core tools. Artifact directories must
be fresh. The provider is `core/bench/resource/owned-read/protocol.vive`.

```sh
.venv/bin/python surface/tests/operations/composition/public_check.py \
  --lake /path/to/pinned/lake --artifacts /tmp/vive-body-source
.venv/bin/python surface/tests/operations/split/control.py --body-surface \
  --lake /path/to/pinned/lake --core-tools-built-from FULL_REVISION \
  --artifacts /tmp/vive-body-runtime
```

The [public source record](../../../../docs/spec/results/surface-operation-body-source.json)
contains 85 actual command receipts: five positives through Surface checking,
private API inspection, emission, Core admission and all three context formats;
26 original source refusals; 18 additional module/source refusals; and six closed
tool boundaries. Provider changes, source drift, contextual names and the full
frame budget have additional unit controls.

The [public runtime record](../../../../docs/spec/results/surface-operation-body-runtime.json)
contains six Reference and 48 native observations, including allocation refusal
and fatal sanitizer runs. Three admitted wrong-policy variants are detected in
18 Reference and 18 native observations. Every variant is emitted through the
actual public Surface CLI. The independently authored receiver and allocation
observer remain unchanged. Strict validators reject substituted probe commands,
lost duties, wrong anchors, hidden bodies and missing refusal observations.

## Earlier experiments and remaining limits

The probes already retain five actual Core-admitted sources, 26 source-located
refusals, all six Reference/48 native observations and 18/18 admitted policy
observations at `b2a8c640`. The shorter Core control is qualified at `779c7fc3`.
These records remain historical probe evidence; they cannot certify the new
public loader by changing a status flag.

The public qualification preserves the original diagnostics and receiver. The
driver still issues receipts and settles/recycles after the client returns.
Custody-valid intent drift remains observable; a newly added provider duty must
appear in a complete contract. Neither is silently converted into a type proof
of application behavior. No general Surface/Core proof, full lifecycle
implementation or OS adapter follows from this bounded admission.

The 43/94-token fragment is about 2.19× smaller; provider-inclusive savings are
only about 3.6%. Required-context, repair and broader-client costs remain open.
The stopped paid authoring cohort remains stopped.
