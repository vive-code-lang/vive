# Captured-root ordering policy

Run `captured` in [ordering.vive](../ordering.vive) with the
[current replay commands](../README.md#run-the-policy).

## Original qualification

The following measurements describe the compiler and inputs at the cited
revisions.

The [23-line policy](candidate.vive) composes checked function-leading captures
with the existing ordering algorithm. It selects `order.conditions` and
`index.fields` once before guards, then uses their typed descriptors through the
count loop. This adds no compiler grammar, Core operation or public ABI.

### Exact frozen replay

[Inputs](CONTRACT.md) `7ddff90dc` preserve all 36 original `4dcb3af2d` cases,
objects, strings, IDs and expected decisions unchanged. New independent histories:
zero. Unmodified CoreA and the direct-field Source precede the captured candidate.

| Treatment | Reference | Safe native |
| --- | ---: | ---: |
| Handwritten CoreA | 36 | 72 |
| Direct-field Source, inline/shared | 72 | 144 |
| Captured Source, inline/shared | 72 | 144 |
| Total | 180 | 360 |

Ten serial O0/O3 builds pass at `cf8ebce23`, with no source/oracle repairs.
Every observation matches the original Reply tag/payload, UTF-8 input regions,
modeled allocations and input snapshots. Selected Source APIs/fingerprints match
exactly. Fresh public bindings retain two borrowed roots and the f2/f3 by-value
success carrier, observed through `Option<(u64,u64)>`. No raw-carrier or native
callback/clear-counter result is added.

Captures eagerly select both roots even for empty orders. Indexed condition
fields/text/directions retain their separate reads. The original 36-row decision cohort does
not establish callback schedules, getter purity, deep snapshots, old getter Err0,
lying-provider, unrestricted-word or full retained-Core ordering parity.

### Which getters run?

Explicit root captures change the calls a Rust host sees. The [untimed observer](getter_trace.py) runs three unchanged rows from the 36-case corpus through the real generated safe Rust binding. The host logs each getter call and returns its original immutable data. Parentheses show root and nested getter counts.

| Existing case | Safe result | Direct fields | Captured roots |
| --- | --- | ---: | ---: |
| Empty order, nonempty index | `Some((1, 0))` | 1 (1 + 0) | 2 (2 + 0) |
| First name mismatches | `Some((1, 0))` | 8 (5 + 3) | 5 (2 + 3) |
| Three fields match forward | `Some((1, 1))` | 32 (17 + 15) | 17 (2 + 15) |

Direct fields first ask for `Order.conditions` and return immediately on empty order. Captured roots also ask for `Index.fields` up front. On the three-field match, direct access calls the two root getters 10 and 7 times. Capturing calls each once. Both policies make the same five nested calls per matched field, in order. They call `Condition.fields` for the length, `Condition.fields` again for text element zero, `IndexField.name`, `Condition.desc` and `IndexField.desc`. A name mismatch returns before the two direction reads. Counts cover the six host-defined getters. Fetching an element from a returned Rust slice is separate.

M5 Max, Apple Clang 21 and rustc 1.96 matched the exact traces in inline and shared modes. Reversing just the two authored capture declarations preserved the empty-order result and reversed the observed root order. Hosts that change values or perform work on access can observe these differences.

```sh
python3 surface/tests/host-ordering/captured/getter_trace.py --lake /path/to/pinned/lake
```

### Source-count diagnostic

[Exact pinned counts](results/source-counts.json), using tiktoken 0.12.0:

| Authored scope | cl100k_base | o200k_base |
| --- | ---: | ---: |
| Captured policy | 213 | 215 |
| Direct-field policy | 204 | 206 |
| Captured + common provider/host | 1,149 | 1,152 |
| Core primary prefix + common, diagnostic | 1,359 | 1,364 |

Captures add nine tokens here. The Core prefix is not separately qualified as a
standalone artifact; the full file contains an extra entry. Captured and uncaptured
schedules differ. None of these counts establishes a matched whole-agent minimum
2× result, speed, deployment size or a reason to make getters implicitly pure.

### Replay and recovery

[Runtime](runtime.py) and [saved inspection](review_saved.py) retain separate
execution and offline checks. Exact per-phase producers, inputs, emitted Core,
C/Rust, tapes and reports are in the [verified release packet](EVIDENCE-20261112.md).
Maintaining a portable helper adds no fresh target qualification.

All 20 owned native outputs were retired: 38,058,920 summed logical bytes;
allocated blocks were not measured. No Cargo cache/new Core build; the shared
Core Lean cache remains for active consumers. Paired draft126/contract137 and
the Core source-review lock stay unchanged: this is composition of existing rules.
