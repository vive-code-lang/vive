# Structured outcome behavior freeze

This corpus was frozen at `a1ab7fc` before structured-outcome compiler support. The bounded implementation now accepts these sources; paired-reference publication and the retained evidence summary are tracked in `surface/PROGRESS.json`. `outcomes.vive` uses the existing candidate `sum` declaration for named, closed, nominal alternatives with zero, one or two scalar payloads. This is a bounded step toward explicit combined operation/cleanup errors, not full aggregate types, nested sums or a resource connector.

`oracle.py` independently fixes 624 callable inputs with literal controls: all four operation/cleanup outcomes, distinct and zero error payloads, direct/local forwarding, copies, matching, reassignment, nullary outcomes and invalid caller inputs. The development export transport is a declaration-order tag plus as many payload words as the largest alternative; inactive words are zero on every construction. Existing scalar and `Result[A,B]` contracts retain their current ABI. This new transport is a development contract, not a production layout freeze.

The `combine` fixture composes two **pure** Results. It does not open a resource or observe finalizer events. `inspect` explicitly selects a diagnostic payload and is not the lossless cleanup API. The separate resource corpus retains acquisition, custody, exactly-once modeled finalization, event order and actual-file controls. Its eight combined-error cases remain the policy authority.

The smaller candidate uses named alternatives to reuse a compact contract across helpers. It does not introduce a record grammar, field access, generic instantiation, recursive storage, foreign sum inputs or resource copying. Constructors require an expected nominal contract; calls/copies infer it. Matching must cover each alternative exactly once with the declared payload arity; `_` discards only an individual scalar payload. Nullary expressions use `Ready()` and nullary patterns use `Ready`.

Before support is claimed, require exact nominal/arity/exhaustiveness diagnostics, source-budget checks, independent reference and native O0/O2/sanitizer observations under both call strategies, preserved output sentinels on traps, and mutations that swap/drop errors or retain stale inactive words. Existing Result/scalar suites remain regressions. Type checking or a handwritten Core model alone cannot pass this gate.

`holdouts.vive` / `holdouts.json` add six literal postimplementation controls: failure while constructing the second payload must preserve all caller sentinels; a single nullary alternative needs only a tag. These are separate from the 624-case freeze. The holdout replay also executes two scalar clients of the frozen nullary `Switch` through standalone Core/reference/native output and checks a source edit changes native behavior.

```sh
./surface/vive check surface/tests/structured/outcomes.vive
./surface/vive api surface/tests/structured/outcomes.vive --entry combine
python3 surface/tests/structured/replay.py --cc clang --lake /path/to/pinned/lake --artifacts /tmp/structured --report /tmp/structured.json
python3 surface/tests/structured/replay.py --holdouts-only --cc clang --lake /path/to/pinned/lake --artifacts /tmp/structured-holdouts --report /tmp/structured-holdouts.json
```
