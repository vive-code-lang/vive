# Structured outcome behavior freeze

This corpus was frozen at `a1ab7fc` before structured-outcome compiler support. The bounded implementation now accepts these sources; paired-reference publication and the retained evidence summary are tracked in `surface/PROGRESS.json`. `outcomes.vive` uses the existing candidate `sum` declaration for named, closed, nominal alternatives with zero, one or two scalar payloads. This is a bounded step toward explicit combined operation/cleanup errors, not full aggregate types, nested sums or a resource connector.

`oracle.py` independently fixes 624 callable inputs with literal controls: all four operation/cleanup outcomes, distinct and zero error payloads, direct/local forwarding, copies, matching, reassignment, nullary outcomes and invalid caller inputs. The development export transport is a declaration-order tag plus as many payload words as the largest alternative; inactive words are zero on every construction. Existing scalar and `Result[A,B]` contracts retain their current ABI. This new transport is a development contract, not a production layout freeze.

The `combine` fixture composes two **pure** Results. It does not open a resource or observe finalizer events. `inspect` explicitly selects a diagnostic payload and is not the lossless cleanup API. The separate resource corpus retains acquisition, custody, exactly-once modeled finalization, event order and actual-file controls. Its eight combined-error cases remain the policy authority.

The smaller candidate uses named alternatives to reuse a compact contract across helpers. It does not introduce a record grammar, field access, generic instantiation, recursive storage, foreign sum inputs or resource copying. Constructors require an expected nominal contract; calls/copies infer it. Matching must cover each alternative exactly once with the declared payload arity; `_` discards only an individual scalar payload. Nullary expressions use `Ready()` and nullary patterns use `Ready`.

Before support is claimed, require exact nominal/arity/exhaustiveness diagnostics, source-budget checks, independent reference and native O0/O2/sanitizer observations under both call strategies, preserved output sentinels on traps, and mutations that swap/drop errors or retain stale inactive words. Existing Result/scalar suites remain regressions. Type checking or a handwritten Core model alone cannot pass this gate.

`holdouts.vive` / `holdouts.json` add nine literal postimplementation controls: failure while constructing the second payload must preserve all caller sentinels; a single nullary alternative needs only a tag; a tag sharing a domain name must not hide that numeric conversion outside constructor context. These are separate from the 624-case freeze. The holdout replay also executes two scalar clients of the frozen nullary `Switch` through standalone Core/reference/native output and checks a source edit changes native behavior.

```sh
./surface/vive check surface/tests/structured/outcomes.vive
./surface/vive api surface/tests/structured/outcomes.vive --entry combine
python3 surface/tests/structured/replay.py --cc clang --lake /path/to/pinned/lake --artifacts /tmp/structured --report /tmp/structured.json
python3 surface/tests/structured/replay.py --holdouts-only --cc clang --lake /path/to/pinned/lake --artifacts /tmp/structured-holdouts --report /tmp/structured-holdouts.json
```

## Focused paired-spec input

Named outcomes have nominal identity. `sum Outcome { Ok(Data), Read(Data), Cleanup(Data), Both(Data,Data) }` defines four alternatives; each has zero to two payloads drawn only from Bool or declared numeric domains. Alternatives must be unique and the declaration nonempty. `_` is reserved for discarded pattern payloads. Generic sums, records, nested outcomes, recursive layouts, outcome parameters and resource payloads remain outside this profile. A helper MUST NOT have the same name as an alternative of its own outcome return type: it would make annotations change whether an expression calls the helper or constructs the alternative. Rename that helper. This also corrects previously accepted ambiguous `Ok`/`Err`-named Result helpers; ordinary scalar helpers and domain conversions retain their contextual meaning. Other existing function and Result syntax is unchanged.

A constructor is checked against the expected enclosing return or annotated/assigned binding contract. Its argument count and nominal payload types must match exactly. Calls and copies infer a complete contract; unannotated standalone constructors do not infer a type from a later use. Copying is an independent scalar value copy. Returning or assigning between different sum names rejects even when their layouts and alternatives coincide. Calls still obey left-to-right scalar argument evaluation, acyclic reachability and existing source, expansion and slot limits.

`match result { Ready => { ... } Failed(first,last) => { ... } }` handles every alternative exactly once, in any arm order. Each pattern has exactly the declared number of bindings; `_` may discard an individual scalar payload. No catch-all arm is admitted. Payload names are arm-local snapshots and may shadow outer bindings; duplicate names within one pattern reject. Mutating the matched value inside an arm neither changes the captured payloads nor executes another arm. Whole-value assignment replaces the complete alternative.

The development callable ABI uses a tag followed by the maximum number of scalar payloads among its alternatives. Tags are zero-based declaration indices. Every constructor resets inactive payload words to zero. A wholly nullary sum therefore publishes just its tag. Both error and success alternatives take Core's ordinary success exit; private failure transports a Surface trap without publishing any output. A trap during the second payload leaves every caller output unchanged. Pointers retain Core's distinct/aligned/writable requirements. No new Core instruction, heap object, Rust wrapper or resource/custody rule is introduced.

`api --entry` includes the named return type and an ordered `sums` definition with its payload domain contracts; unused local sums are excluded from that selected response. Reordering alternatives changes the fingerprint, since the development ABI tag assignment changes. Body-only edits preserve the public fingerprint. Existing scalar/Result metadata remains unchanged when no named sum is included. Public outcome-valued parameters remain unsupported, so tag validity is currently an internal construction invariant, not an untrusted foreign-input check.

These are focused source/ABI facts for the next combined paired edition; they do not update the Core source-review pin or relabel earlier native evidence. `docs/spec/results/surface-structured.json` identifies the frozen oracle, tested base and later implementation commit. Pure `combine` does not establish resource finalization, which remains under its separate policy and tests.

The [three-cause extension](three-causes/README.md) separately qualifies a third
copyable field while retaining this original two-field corpus unchanged. Owned
outcome limits and the resource/trap contracts remain separate.
