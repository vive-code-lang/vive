# A real vector through Surface

The bounded Surface client uses Core's existing typed vector through a small
opaque adapter. It fills and drains the vector, preserves accepted values on
refused growth, and releases storage after ordinary exits and modeled traps.
No Surface compiler, syntax, generic or public-owner rule changed.

The [32 literal cases](cases.json) were frozen at `61e26a79`. At `d2c81938`,
with coherent Core tools `61e26a79`, Clang and GCC each pass **64 Reference and
192 native observations**, three resource refusals and four admitted mutations.
The native allocator forces successful growth to move and checks every requested
size, allocation attempt, free, live block and trap-output sentinel. All four
sanitizer batch logs are empty. [Surface evidence](../../../../docs/spec/results/surface-vector.json)

A corrupted pop returns the wrong value. Another admitted adapter clears the
accepted prefix when growth refuses: custody still checks, but both independent
observers detect lost values. The checker separately rejects abandonment, double
release and use after release. Release itself is infallible in this adapter;
its declared Surface refusal branch is not an exercised real-library path.

A separate full replay at `05210242`, with all Core tools rebuilt from that
same revision, passes both Surface strategies and both handwritten Core arms
after the one-bit compiler optimization and unread-slice integration. Each
compiler repeats 64 Reference / 192 native observations per treatment, with
the original refusal and mutation controls. All eight sanitizer batch logs are
empty. The original reports and source-count pins stay unchanged.
[Reconciled evidence](../../../../docs/spec/results/surface-vector-reconciled.json)

## Strong Core controls and complete costs

Handwritten Core can use either the same adapter or the library directly.
Both controls pass the same 32-case oracle at `9cff7e25` with `61e26a79` tools:
64 Reference and 192 native observations per compiler, plus four admitted
wrong-head/missing-guard mutations. [Core evidence](../../../../docs/spec/results/surface-vector-core.json)

The [counter and protocol](ACCOUNTING.md) were committed at `3cce15b9` before
measurement. They check every counted file against its qualified Git version.
Whole-file comments, declarations and task-specific adapters remain counted.

| Accounting boundary | Surface | Core, same adapter | Direct Core |
| --- | ---: | ---: | ---: |
| Task-authored, cl100k | 702 | 672 | **377** |
| Task-authored, o200k | 702 | 671 | **376** |
| Full source closure, cl100k | 2,372 | 2,342 | **2,047** |
| Full source closure, o200k | 2,374 | 2,343 | **2,048** |

Surface loses this comparison: about **1.86x** the authored tokens and **1.16x**
the complete closure. Its client costs 432 tokens and its adapter 270. Even a
hypothetically free adapter would leave the current client larger than direct
Core. Removing wrappers alone cannot satisfy the target on this task.
[Counts and per-file breakdown](../../../../docs/spec/results/surface-vector-counts.json)

The shared library alone costs 1,670/1,672 tokens; even zero Surface authored
source could not halve this tiny task's complete closure. That boundary is a
whole-file delivery scenario, not emitted code or actual agent retrieval. Keep
it separate from task-authored source and the still-unmeasured whole-agent gate.
This result identifies work to remove; it is not a reason to weaken the target
or inflate the Core denominator. One visible task is not the aggregate gate.

## Reproduce

```sh
python3 surface/tests/collections/vector/replay.py --lake /path/to/pinned/lake \
  --cc clang --core-tools-built-from FULL_BUILD_COMMIT \
  --artifacts /tmp/vector-surface --report /tmp/vector-surface.json
python3 surface/tests/collections/vector/core_replay.py --lake /path/to/pinned/lake \
  --cc clang --core-tools-built-from FULL_BUILD_COMMIT \
  --artifacts /tmp/vector-core --report /tmp/vector-core.json
.venv/bin/python surface/tests/collections/vector/count.py --output /tmp/vector-counts.json
```

Repeat execution with GCC, fresh directories and unchanged committed source.
The initial adapter drafts failed admission for a missing storage profile and
selection of the separate System-frame vector facade. The corrected target is
`core/std/owned_vector.vive`; no oracle changed. The full matrices above passed
on their first committed replay attempts.

This is finite integration evidence under existing S-LIBRARY-001/S-OWNER-001/005
rules; paired D37/C36 remains compatible. Its new borrowed unread slices do
not change this client or expose general Surface borrowed views. It does not add borrowed elements,
Surface generics, public owners, concurrency, cancellation or arbitrary foreign
fault safety. Runtime speed, binary footprint and actual agent costs remain
unmeasured here.
