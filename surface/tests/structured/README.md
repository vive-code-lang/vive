# Structured outcome behavior freeze

The [`combine` fixture](outcomes.vive) joins two pure operation results
into a named sum. The alternatives record success, a read error, a cleanup
error or both errors in order. Check the returned tag and payload words
together. Zero is a valid error value, and any inactive payload word must
be cleared. To observe actual acquisition or finalization, use the
[resource corpus](../resources/README.md#operation-and-cleanup-errors).

## Inspect the return type

From the repository root, build with the [pinned toolchain](../../../core/README.md#try-it).
Then inspect the API for the entry that combines the results.

```sh
./dev build
./surface/vive check surface/tests/structured/outcomes.vive
./surface/vive api surface/tests/structured/outcomes.vive --entry combine
```

The API names `Outcome` as the return type. Under `sums.Outcome`, look
for `Ok`, `Read`, `Cleanup` and `Both` in that order. The declaration
index is the zero-based tag. `Both` has two `Data` payloads, so the
original callable fixture reserves two payload words for each alternative.

## Check the returned words

The [replay](replay.py) checks inline and shared calls through Core
admission, the reference interpreter, and native builds at `-O0`,
`-O2` and with ASan/UBSan. Set `LAKE` to the absolute path to the
pinned Lake executable. Install GCC with its sanitizer runtimes for the commands below.

```sh
run_dir=$(mktemp -d)
python3 surface/tests/structured/replay.py --cc gcc --lake "$LAKE" \
  --artifacts "$run_dir/original" --report "$run_dir/original.json"
python3 surface/tests/structured/replay.py --cc gcc --lake "$LAKE" --holdouts-only \
  --artifacts "$run_dir/holdouts" --report "$run_dir/holdouts.json"
```

| Report | Cases and failure modes |
| --- | --- |
| `original.json` | [624 callable inputs](oracle.py) frozen at `a1ab7fc` before implementation. The replay also introduces three deliberate faults that swap errors, drop a cleanup error or leave stale padding. |
| `holdouts.json` | [Nine later inputs](holdouts.json) for a trap during second-payload construction, a single nullary alternative and a constructor sharing a domain name. The replay also checks two standalone clients and an edited source. |

Inspect each report's `status` and `runs` to locate the failing strategy
or native profile. The [original receipt](../../../docs/spec/results/surface-structured.json)
identifies the versions tested for the first qualification.

## Focused paired-spec input

This section records the scope of the original two-payload profile. See the
[Surface specification](../../spec/SPEC.md) for current admission rules and
the [three-cause extension](three-causes/README.md) for its later fixture.

Named outcomes have nominal identity. `sum Outcome { Ok(Data), Read(Data), Cleanup(Data), Both(Data,Data) }` defines four alternatives; each has zero to two payloads drawn only from Bool or declared numeric domains. Alternatives must be unique and the declaration nonempty. `_` is reserved for discarded pattern payloads. Generic sums, records, nested outcomes, recursive layouts, outcome parameters and resource payloads remain outside this profile. A helper MUST NOT have the same name as an alternative of its own outcome return type: it would make annotations change whether an expression calls the helper or constructs the alternative. Rename that helper. This also corrects previously accepted ambiguous `Ok`/`Err`-named Result helpers; ordinary scalar helpers and domain conversions retain their contextual meaning. Other existing function and Result syntax is unchanged.

A constructor is checked against the expected enclosing return or annotated/assigned binding contract. Its argument count and nominal payload types must match exactly. Calls and copies infer a complete contract; unannotated standalone constructors do not infer a type from a later use. Copying is an independent scalar value copy. Returning or assigning between different sum names rejects even when their layouts and alternatives coincide. Calls still obey left-to-right scalar argument evaluation, acyclic reachability and existing source, expansion and slot limits.

`match result { Ready => { ... } Failed(first,last) => { ... } }` handles every alternative exactly once, in any arm order. Each pattern has exactly the declared number of bindings; `_` may discard an individual scalar payload. No catch-all arm is admitted. Payload names are arm-local snapshots and may shadow outer bindings; duplicate names within one pattern reject. Mutating the matched value inside an arm neither changes the captured payloads nor executes another arm. Whole-value assignment replaces the complete alternative.

The development callable ABI uses a tag followed by the maximum number of scalar payloads among its alternatives. Tags are zero-based declaration indices. Every constructor resets inactive payload words to zero. A wholly nullary sum therefore publishes just its tag. Both error and success alternatives take Core's ordinary success exit; private failure transports a Surface trap without publishing any output. A trap during the second payload leaves every caller output unchanged. Pointers retain Core's distinct/aligned/writable requirements. No new Core instruction, heap object, Rust wrapper or resource/custody rule is introduced.

`api --entry` includes the named return type and an ordered `sums` definition with its payload domain contracts; unused local sums are excluded from that selected response. Reordering alternatives changes the fingerprint, since the development ABI tag assignment changes. Body-only edits preserve the public fingerprint. Existing scalar/Result metadata remains unchanged when no named sum is included. Public outcome-valued parameters remain unsupported, so tag validity is currently an internal construction invariant, not an untrusted foreign-input check.

These are focused source/ABI facts for the next combined paired edition; they do not update the Core source-review pin or relabel earlier native evidence. `docs/spec/results/surface-structured.json` identifies the frozen oracle, tested base and later implementation commit. Pure `combine` does not establish resource finalization, which remains under its separate policy and tests.

The [three-cause extension](three-causes/README.md) separately qualifies a third
copyable field while retaining this original two-field corpus unchanged. Owned
outcome limits and the resource/trap contracts remain separate.
