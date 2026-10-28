# Proposed private operation-body admission

Proposal for the next paired-spec handoff. Neither source form is admitted by
the public loader yet; Core still owns the shared specification paths. The
qualified implementation and controls remain independently usable as probes.

## Source choice

Admit the **direct-continuation** form only. Keep the explicit `ok`/`err` form as
an experimental control, rather than add two equivalent surface spellings.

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

## Proposed contract addition

Add S-OWNER-009 as a bounded extension of S-OWNER-008. Preserve the latter's
actual provider query, exact retained root, closed opaque nominal arguments,
private-only transport, literal binding restrictions and reserved-name checks.
Initially admit one private body declaration in a standalone module: no imports,
local types, ordinary functions, mixed declarations or public body export.
An explicit Surface import named `core` must retain its existing resolution;
it must not activate this provider-body profile or silently discard a body.

The actions are local raw-word initialization with `:=`, word-buffer exchange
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

Source/token/generated-work budgets still apply. The probe now checks the
256-slot bound on the entire emitted frame, including hidden literal slots and
locals, rather than only counting visible result roles. Preserve that check in
the public path; the separate action-count bound is not a substitute.

## Public-tool integration

- The probe now separates `parse_branches` from checked-provider `elaborate`.
  Parsing needs no provider and stops at the declaration boundary; elaboration
  builds fresh lexical views and adds omitted exits without mutating the syntax.
  Integrate this split into the ordinary parser without enabling unreviewed bodies.
  Re-elaboration tests cover new duties on both exits and provider/local name
  collisions; parsed syntax is never authority to reuse an earlier contract.
- Extend the module checker and private-unit dispatcher while retaining stale
  source checks, import precedence and all old forwarding-only behavior.
- Make `check`, `emit-core-unit` and private authoring context describe the
  admitted profile truthfully. Keep public `api`, standalone execution and native
  owning export closed. Do not accidentally relabel these bodies as static aliases.
- Return complete ordered roles, types, anchors and both exit sets in every
  context format, plus the distinction between written and identity-forwarded
  exits. Preserve action maps and declaration maps for generated forwarding.
- Keep the provider-query freshness boundary explicit: a source revision alone
  does not bind an independently changed provider or compiler.

These changes affect the Surface loader/context, not Core semantics or ownership
rules. Review both specs, grammar and VC-004/005/011/012/013 mappings together,
with an explicit unchanged-Core compatibility statement. Preserve the existing
source review lock unless an actual Core interface review warrants its refresh.

## Evidence required before publication

The probes already retain five actual Core-admitted sources, 26 source-located
refusals, all six Reference/48 native observations and 18/18 admitted policy
observations at `b2a8c640`. The shorter Core control is qualified at `779c7fc3`.
These records remain historical probe evidence; they cannot certify the new
public loader by changing a status flag.

The public path must recompile these sources through real CLI calls, preserve
their expected contexts/maps and repeat the independent receiver. Add entry,
import, mixed-module, host/export, frame-budget and source-drift controls. Preserve
the existing forwarding and all older source rejection fixtures. Record where
custody-valid intent drift and a new provider duty affect the derived contract;
neither must be misreported as an ownership error.

`public-source.json` now freezes eighteen additional module/source refusals and
the tool/context boundaries before integration. Its expectations are prospective,
not a passing CLI report. Reuse the original five positives and 26 source-located
refusals without changing their diagnostics to accommodate the loader. In
particular, literal parsing must not turn the body's word diagnostics into an
unrelated forwarding error, and explicit imports must not erase an attached body.

Rebuild both specification editions, run affected conformance and reader checks,
and retain the actual source/tool pins before publishing with a verified board
handoff. No general Surface/Core proof, full lifecycle implementation or OS
adapter follows from this bounded admission.

The 43/94-token fragment is about 2.19× smaller; provider-inclusive savings are
only about 3.6%. Required-context, repair and broader-client costs remain open.
The stopped paid authoring cohort is not restarted by this proposal.
