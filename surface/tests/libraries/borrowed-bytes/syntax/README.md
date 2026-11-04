# Read-only access and window positions

These are S4 development comparisons after the [qualified normal byte bridge](../admission/NORMAL-TOOLS.md).
They change no admitted grammar, compiler behavior or paired contract. The eight
clients are reused public examples, not an independent held-out agent cohort.

## Derive access from an explicit type

Today, `run(view input:Bytes)->Bool` explicitly states both a read-only type and
its access. The proposed `run(input:Bytes)->Bool` would derive the same access
from the resolved builtin type. Keep the longer spelling accepted, the explicit
type mandatory and the canonical API's `view` permission visible. Ordinary
declared types named `Bytes` must keep their existing value/owner meaning.

The [frozen comparison](readonly-access.json) includes whole roots, Source
helpers, imports, checked providers and three value-identity controls. Adoption
would intentionally supersede the earlier `implicit-access` unsupported-profile
refusal; its historical receipts must remain unchanged. Every other lifetime,
storage, mutation, declaration and host restriction remains necessary. Inferred
private byte parameters are a separate problem: late type resolution must not
allow an earlier alias or stored use to bypass checking.

Count each complete authored module set, without minifying either spelling:

```sh
.venv/bin/python surface/tests/libraries/borrowed-bytes/syntax/source_costs.py \
  --report /tmp/vive-readonly-spellings.json
```

These source counts do not price teaching two spellings, API/context delivery,
diagnostics, repairs, Core authoring, compiler time or deployment. The compact
candidate is unimplemented. A small source saving alone does not pass the
whole-agent minimum 2x gate or justify priority over larger missing capabilities.

The separate `check_current.py --artifacts DIR --lake PATH` receiver checks both
spellings through the actual CLI. It expects the current five candidate refusals
and eleven accepted control/value cases; it does not claim to execute the new
spelling. Use a fresh artifact directory so failed receipts remain preserved.

## Measured scope

Clean receiver `a072a871` passes all sixteen current Source checks: eleven
accepted forms and five expected missing-access refusals. The proposed spelling
still does not compile. [Complete checks](../../../../../docs/research/results/borrowed-byte-calls/syntax/current-checks.json)
and [token counts](../../../../../docs/research/results/borrowed-byte-calls/syntax/source-counts.json)
retain their actual revision and tool receipts.

Both `cl100k_base` and `o200k_base` count 370 control tokens and 358 candidate
tokens across the eight authored module sets: twelve tokens, or 3.24%, saved.
This supports keeping access derivation as a small ergonomic candidate. It does
not support making it the main token-efficiency strategy. Prioritize removing
unnecessary domain scaffolding and improving real task completion; measure those
separately before adopting either rule.

## Separate positions from application domains

The [literal-position contract](POSITIONS.md), [value corpus](literal-positions.json)
and [effect-order corpus](literal-ordering.json) freeze the next experiment before
implementation. They distinguish current admission from candidate expectations;
their presence does not enable the new forms or establish runtime qualification.

At `04140d49`, `input[0..1]` fails because neither bound has a determined numeric
domain. `input[0..last]` also fails when `last` has domain `2..9`: zero is inferred
as that application domain. Explicit domain-valued bounds remain accepted.

Explore exact compile-time positions with the existing `first <= last <= extent`
obligation. Do not add an arbitrary default machine integer or silently widen
nonliteral expressions. Before implementation, decide representable limits,
static versus dynamic refusal, arithmetic bounds, source-order effects and empty
end windows. Freeze independent literal answers, malformed cases, guard-page and
publication observations. Include before-entry refusal versus provider `Err`,
ignored invalid results and both actual Core/reference/native paths. This is an
unselected research lead, not additional Surface syntax.

A narrow next experiment should distinguish a bare literal position (including
parenthesized literals) from an ordinary domain-valued expression. Do not
silently give `first + 1` new arithmetic or fold away an intermediate domain
failure. Core word transport constrains lowering; it does not define a global
Surface integer default. Review the [Core word/grammar boundary](../../../../../core/spec/SPEC.md)
and the existing Surface literal budget before fixing representable limits.

Keep logical range failures at their window-evaluation point, after preceding
arguments and before later arguments or the provider. Literal lowering must not
hoist observable work across that point. A future freeze should cover zero,
empty/end windows, descending bounds, both word-width boundaries, mixed nominal
bounds and wrong translations that wrap constants or interpret an endpoint as a
count. Test large constants against tiny guarded inputs; do not pretend to
allocate a maximum-length live buffer or infer host liveness from address checks.
