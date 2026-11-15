# Moving a package procedure between Surface and Core

The builds at `87c38d5e3` use the same declarations, callers, exported names, input tape and release flags. Only the defining procedure's language changes. The packet fixture has a Core caller, a policy, and a Core little-endian byte reader with separate success and refusal continuations. A separate integration client calls the policy from Surface. [Package and guide](../../../core/design/packages.md#mix-surface-and-core-procedures) · [Source fixtures](../../../core/tests/integration/packages/mixed) · [Study source](../../studies/core/compiler_exports/mixed_packages.py)

## Native execution

Each sample is a fresh process with a warm-up followed by one million timed calls. The program checks the result and the refusal behavior before timing, then checks the accumulated result for both loops. It alternates offsets across a 256-entry tape in a 16- or 4,096-byte buffer. Each successful call reads four bytes. The larger buffer spreads the same four-byte reads over more addresses. Within each of nine trials the runner shuffles the language, package layout and buffer size. The last column is the paired Surface-minus-Core median, with the middle half of paired differences in brackets. All values are ns/call.

| Host | Body visibility | Buffer bytes | Surface | Core | Paired Δ [Q1, Q3] |
| --- | --- | --- | --- | --- | --- |
| Apple M5 Max | Source | 16 | 2.972 | 2.767 | +0.170 [-0.425, +0.687] |
| Apple M5 Max | Source | 4096 | 2.625 | 3.605 | -0.566 [-0.878, -0.255] |
| Apple M5 Max | Archive with bodies | 16 | 2.737 | 2.754 | +0.348 [-0.585, +0.916] |
| Apple M5 Max | Archive with bodies | 4096 | 3.584 | 2.535 | +0.477 [-0.153, +1.107] |
| Apple M5 Max | Object-only archive | 16 | 3.082 | 2.843 | +0.639 [-1.125, +1.445] |
| Apple M5 Max | Object-only archive | 4096 | 2.146 | 2.540 | -0.096 [-0.229, +0.477] |
| Xeon 8573C | Source | 16 | 12.605 | 12.667 | -0.001 [-0.071, +0.252] |
| Xeon 8573C | Source | 4096 | 12.509 | 12.529 | -0.021 [-0.162, +0.008] |
| Xeon 8573C | Archive with bodies | 16 | 12.564 | 12.597 | -0.022 [-0.045, +0.010] |
| Xeon 8573C | Archive with bodies | 4096 | 12.595 | 12.516 | +0.029 [+0.016, +0.932] |
| Xeon 8573C | Object-only archive | 16 | 12.588 | 12.603 | +0.004 [-0.015, +0.011] |
| Xeon 8573C | Object-only archive | 4096 | 12.510 | 12.516 | -0.006 [-0.107, +0.048] |

The last step separately compares the linked instruction section from the two builds on every trial. All three placements on both machines produced the same bytes across languages. The M5 measurements varied more between processes than the Xeon measurements.

| Host | Build | Surface bytes | Core bytes | Linked text |
| --- | --- | --- | --- | --- |
| Apple M5 Max | Source | 296 | 296 | Identical |
| Apple M5 Max | Archive with bodies | 296 | 296 | Identical |
| Apple M5 Max | Object-only archive | 296 | 296 | Identical |
| Xeon 8573C | Source | 409 | 409 | Identical |
| Xeon 8573C | Archive with bodies | 409 | 409 | Identical |
| Xeon 8573C | Object-only archive | 409 | 409 | Identical |

## Compiler and rebuild costs

Cold semantic checking excludes native compilation. Cold native build includes checking, optimization, Clang compilation and linking. Each uses an empty, independent package cache and an already installed compiler. Incremental rows reuse the immediately preceding cache. Times are whole-command median milliseconds, shown as **Surface / Core**. In the move row that means **Surface → Core / Core → Surface**. The four count columns are per operation and were constant across both arms, all nine trials and both machines.

| Operation | M5 ms | Xeon ms | Frames checked | Frames reused | Units planned | Objects compiled |
| --- | --- | --- | --- | --- | --- | --- |
| Cold semantic check | 265.3 / 266.6 | 152.4 / 132.7 | 3 | 0 | 0 | 0 |
| Cold native build | 390.2 / 374.9 | 268.5 / 239.7 | 3 | 0 | 3 | 3 |
| No-op native build | 231.5 / 225.6 | 80.2 / 79.9 | 0 | 0 | 0 | 0 |
| Edit policy body | 370.6 / 355.2 | 229.9 / 199.5 | 1 | 2 | 1 | 1 |
| Move policy body | 356.9 / 384.0 | 243.4 / 259.7 | 1 | 2 | 3 | 1 |
| Edit declared effect | 280.1 / 265.0 | 156.9 / 141.2 | 0 | 3 | 0 | 0 |

Moving the body reopened the policy, reused the other two procedure frames, planned three native units and compiled one object. The ordinary private edit changed one plan and one object. Adding a declared spawn effect reran package admission and the logical contract checks, reused three Core frame proofs and produced the same native code for this program. A change that affects a consumed body or a public representation can invalidate more work. The release records include the member and object names, link decisions and timings for archiving and consuming dependencies.

Peak RSS in MiB, again Surface / Core. The study records the OS process high-water mark. A peak for the entire concurrent process tree would require sampling its combined resident memory. [Measurement code](../../process_memory.py)

| Host | Cold check | Cold native build | Body move |
| --- | --- | --- | --- |
| Apple M5 Max | 46.6 / 46.3 | 49.2 / 48.8 | 48.7 / 48.9 |
| Xeon 8573C | 78.8 / 78.0 | 96.8 / 96.8 | 96.8 / 96.8 |

## Private and shared workers

A held-out ordering helper compares two domain-constrained words. A single root calls it directly. A second root reverses the arguments and makes the worker shared. In the mixed configuration the helper is Surface and its callers are Core. In the uniform controls every body is authored in the named language. Each host entry checks its raw word-domain precondition. Internal calls pass already admitted values. Nine trials per root and language use the same checked input pairs, in shuffled order. Times are median ns/call. Units count compiled translation units, including the public host roots.

| Host | Roots | Bodies | Native units | Text bytes | Matches Core text | First ns | Second ns |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Apple M5 Max | 1 | core | 2 | 136 | Yes | 1.202 | — |
| Apple M5 Max | 1 | mixed | 2 | 136 | Yes | 1.211 | — |
| Apple M5 Max | 1 | surface | 2 | 136 | Yes | 1.226 | — |
| Apple M5 Max | 2 | core | 5 | 364 | Yes | 1.998 | 1.935 |
| Apple M5 Max | 2 | mixed | 5 | 364 | Yes | 1.934 | 1.945 |
| Apple M5 Max | 2 | surface | 5 | 364 | Yes | 1.897 | 1.916 |
| Xeon 8573C | 1 | core | 2 | 293 | Yes | 3.352 | — |
| Xeon 8573C | 1 | mixed | 2 | 293 | Yes | 3.233 | — |
| Xeon 8573C | 1 | surface | 2 | 293 | Yes | 3.348 | — |
| Xeon 8573C | 2 | core | 5 | 499 | Yes | 4.681 | 4.027 |
| Xeon 8573C | 2 | mixed | 5 | 499 | Yes | 4.496 | 4.059 |
| Xeon 8573C | 2 | surface | 5 | 499 | Yes | 4.607 | 4.027 |

## Correctness and reproduction

The unchanged-caller test exercised six packet inputs for each implementation in Core Reference and 42 native observations across direct, source-imported and compiled clients. The independent receiver checked twelve manual Reference and native pointer outcomes, seven static obligations and five imported-effect cases. It also exercised three-module nominal identity, rejected raw host inputs without writing result slots, mutable borrows and writes before refusal, a wrong loan origin, both outcomes of a generated task worker, five valid or invalid stdlib UTF-8 inputs for both policy bodies, and fourteen one-head histories through a generic owned-vector package. Surface still requires a Core body for a general returned loan. [Paired driver](../../../core/tests/integration/packages/mixed_check.py) · [Independent observations and applications](../../../core/tests/integration/packages/mixed_oracle.py)

Run the commands from the repository root after building `packageCore`. Production builds used Clang -O3 and ordinary linking without ThinLTO. The M5 used Apple clang version 21.0.0 (clang-2100.4.1.1) and the Xeon used Ubuntu clang version 18.1.3 (1ubuntu1).

```sh
python3 benchmarks/studies/core/compiler_exports/mixed_packages.py --rounds 9 --calls 1000000 --output /tmp/mixed-packages.json
python3 benchmarks/studies/core/compiler_exports/mixed_packages.py --placement --rounds 9 --calls 1000000 --output /tmp/mixed-placement.json
python3 scripts/artifacts.py restore mixed-packages --from release
```

The [private evidence asset](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/mixed-packages-20261115.tar.gz) contains raw samples for both hosts, semantic receipts, and the earlier trial that exposed a native frame allocation when scalars used general staged storage. Final lowering holds successful scalar results in word locals. The Xeon packet control also caught a four-byte difference in the bounds test. Expressing the check as `offset <= length && length - offset >= width` gave Clang the same instructions for either body.

## Word subviews and final revision

At `7fc64b0b3`, a Surface caller can lend a word-span slice directly to either implementation. Four cases distinguish a nonempty slice, a valid empty slice, reversed bounds and an end past the backing span. Both Reference and native execution preserved the ordinary constructor on the empty slice and left the output sentinel untouched on invalid bounds. This follow-up also passed 82 existing word-span tests. The preceding full Surface run completed 2,842 tests with 38 skips through `./dev check surface`. [Regression fixture](../../../core/tests/integration/packages/mixed_oracle.py)

Both hosts repeated the nine-trial package and worker studies at this revision. All six packet comparisons and all twelve worker-placement configurations retained the same linked instructions as their respective all-Core controls. Moving the policy still compiled one native object and rechecked one procedure. Times below are medians, Surface / Core. The move column gives Surface → Core / Core → Surface.

| Host | 16 B ns/call | 4,096 B ns/call | Cold check ms | Cold build ms | No-op ms | Body edit ms | Body move ms |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Apple M5 Max | 2.72 / 3.05 | 2.25 / 2.53 | 287 / 277 | 413 / 407 | 239 / 246 | 382 / 368 | 398 / 390 |
| Xeon 8573C | 12.61 / 12.57 | 12.54 / 12.52 | 155 / 134 | 265 / 250 | 81 / 81 | 230 / 209 | 214 / 242 |

Per-trial samples and the complete semantics transcripts for this revision are in the [follow-up evidence asset](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/mixed-packages-word-subviews-20261115.tar.gz). The same restore command retrieves both runs.

Shahzad’s separately authored task-worker client froze three expected results before implementation. His Linux run returned `Ok(8)`, `Ok(24)` and `Ok(24)` in both Reference and through the native pointer ABI. Both teams’ work was merged at `d68f3f919`. [Frozen client and independent qualification](../../../surface/tests/package-interop/task-projection/STATUS.md)
