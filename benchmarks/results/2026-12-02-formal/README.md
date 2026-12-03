# Formal coverage and its cost

The [earlier execution proof](../2026-12-02-typed-programs/README.md) covered
12 of 43 durable KV and Benchmarks Game entries. On December 2, 2026, **all 43**
earned whole-program certificates. Both compilers produced identical executables
for the server and all ten games on both machines. Two individual FFmpeg
exports took longer to compile. Checking occupancy in a hash collection
cost up to 4.7% in the measured workloads.

We compared [`b9a3a13e5d`](https://github.com/vive-code-lang/vive/tree/b9a3a13e5d839684173388751c2bab332aee6a75) with
[`91fb6caa5f`](https://github.com/vive-code-lang/vive/tree/91fb6caa5fe09ad54b8d5154c591027070cf887c).
[`ba8be5de93`](https://github.com/vive-code-lang/vive/commit/ba8be5de939bbb2c4eeb716d309e68e00008537a)
also makes the native fault-injection test work with Apple's linker. The machines were
an Apple M5 Max with Apple Clang 21 and a Linux Xeon Platinum 8573C with Clang 18.1.3.
Both used Lean 4.19.

## What completeness means

For a resolved Core graph and a selected call-preservation plan, a terminating
[decision procedure](../../../core/design/explicit-typing.md) reconstructs
annotations exactly when the independent typing rules admit such an assignment.
This includes loan origins, reachable frames, permissions, grants, fault cleanup
and both call exits. A separate check compares the compiler's recorded masks
with the inferred ones. A malformed mask can fail even when reconstruction succeeds.

The [Surface proof](../../../surface/design/inference-proof.md) starts with
resolved definitions. It checks the selected bodies and method bindings together.
With the same external replies, the expanded source and linked Core have the
same possible completed Reference outcomes, memory and provider state.
The [execution proofs](../../../core/design/checked-declarations.md#what-survives-execution)
track active and parked owners, loans, writes, pending results and fault disposal.
The [native validator](../../../core/design/loop-optimizer.md#when-a-check-can-disappear)
checks the final access and the gate under which a check can be omitted.

The proof does not cover every possible source spelling, acceptance by the
production frontend, arbitrary optimization rewrites, rendering C, machine
code, or real devices. Inputs must satisfy the declared ownership and layout
conditions. Foreign workers must obey their contracts. The
[journal proof](../../../core/tests/integration/foreign_callback/README.md#journal-writes-before-acknowledgement)
requires reported writes covering the full packet and a successful sync on
the same file. Refusal after 12 of 22 bytes gave no acknowledgement.
Persistence on disk still depends on the provider and filesystem.

## Coverage

Each row counts concrete roots of execution. The rows overlap. Every entry
in the first numeric column passed typing, link selection and whole-program
correspondence. The last two columns describe ownership and write authority.

| Selection | Entries | Surface evaluation | No provider obligations | Conditional on providers |
| --- | ---: | ---: | ---: | ---: |
| Standalone files | 32,377 | 25,054 | 18,249 | 14,128 |
| Package members | 335 | 317 | 275 | 60 |
| Explicit client/provider fixture pairs | 947 | 947 | 739 | 208 |
| KV and games, including helpers | 106 | 106 | 56 | 50 |
| KV procedures and ten game entry points | 43 | 43 | 18 | 25 |

- Of 6,812 tracked files, 5,364 passed declaration typing, 37 had no bodies
  and 1,411 did not admit in isolation. They include rejection tests and
  clients that require imports. Of the 5,364, 105 had no concrete local entry.
  All 7,323 entries without a Surface evaluation proof were identified by
  source name as Core workers. The same holds for the 18 package members.
- Of 30 manifests, 27 had typable declaration graphs and three contained
  schemes only. Ten needed their fixtures' generated source or archives.
  Of 296 client/provider pairs identified in Surface test metadata, 227
  admitted. Of the 69 unavailable pairs, 27 clients admitted on their own.
  The explicit library reader expects a Surface module.
- All 136 entries with worker splits earned separation and scheduled bounds
  proofs, 116 without provider obligations. The stronger proof that every
  modeled step can run applies to 63. The other 73 have an unsupported
  prerequisite for that theorem. All three entries declaring `deadlock_free`
  earned the instruction-level progress proof. It rules out a state where
  all remaining work is blocked on modeled waits or joins, assuming valid
  distinct handles and declared behavior. It makes no fairness or termination claim.
- Native transfer and bounds reports were available for 32,367 standalone
  entries. Six more used the shrink fixture's 64-byte, 64-aligned host type.
  Four file-owner examples used an explicit **symbolic** eight-byte handle
  and destructor grant. All ten then passed the plan checks. This does
  not verify a host destructor or an OS file handle.

Each program has a list of assumptions and the first unsupported instruction
for a claim that failed. Inspect the status of the claim, even when the
query exits successfully.

```sh
./dev coverage . --recursive --typing --report /tmp/typing.jsonl
./dev coverage . --recursive --report /tmp/entries.jsonl
./dev coverage examples/durable-kv/service service.main
./dev coverage core/std/tests/sync/results.vive outcomes --waits
python3 core/tests/integration/tooling/programs.py
```

## Compile and rebuild time

Six pairs alternated the baseline and revised package compiler on the same
KV source. Each arm used a new cache, repeated the build unchanged and
then edited the polling interval. Cells give earlier → revised medians of
wall time and peak process RSS. RSS excludes concurrent child-process totals.

| KV build | Objects compiled | M5 Max | Xeon |
| --- | ---: | --- | --- |
| Fresh | 32 | 1,389 → 1,413 ms<br>135.9 → 136.6 MiB | 2,268 → 2,281 ms<br>147.4 → 148.7 MiB |
| Unchanged | 0 | 64.8 → 65.1 ms<br>33.8 → 33.7 MiB | 84.6 → 87.6 ms<br>24.8 → 24.8 MiB |
| One edit | 1 | 490 → 477 ms<br>92.4 → 92.8 MiB | 913 → 903 ms<br>126.5 → 128.0 MiB |

The separate export clock includes process startup, source loading, planning
and C rendering. It excludes Clang and execution. Each cell gives the median
in milliseconds over 16 alternating pairs. All five C outputs matched byte
for byte. Validation costs depend on the control flow and proof obligations.

| Export | M5 Max | Xeon |
| --- | ---: | ---: |
| SCC `scc_time` | 30.9 → 30.5 | 49.0 → 49.4 |
| SCC `scc_words` | 32.3 → 47.9 | 48.8 → 81.7 |
| MJPEG `mjpeg_decode_scalar` | 94.9 → 109.2 | 196.3 → 230.7 |
| Typed lanes `scatter` | 41.5 → 41.2 | 71.4 → 70.6 |
| Call bounds `weave` | 26.1 → 26.4 | 37.7 → 39.6 |

The optional proof inventory is a third clock. Sharing a checked body across
roots reduced an early HEVC inventory run from 132 to 2.1 seconds on M5
and 282 to 3.3 seconds on Xeon. These are development measurements between
versions of the reader. Normal builds do not run the inventory.

## Native execution

Both server binaries replayed journals across revisions, including builds
from precompiled dependencies. All ten games passed the small independent
checks. Identical executables supply stronger evidence of unchanged generated
code here than a small change in elapsed time.

The target-selected MJPEG exports also matched. The same three images decoded
to identical pixels, within one intensity level of an independent cosine
oracle. Tests used a 24×16 grayscale scan, 145×96 subsampled image with
restarts and 32×32 three-scan image. This exercises a loop that calls helpers
before deciding whether to continue. The optimizer proves preservation on
each exit that returns to the loop. An unavailable or replacing callee keeps
the check.

### Hash collection tradeoff

A link within capacity can point at a vacant cell. Lean did not establish the
full mutation history of the directory, so the generated lookup checks occupancy.
After a successful borrow the compiler can load the next link before comparing
keys. The [proof](../../../core/Vive/Core/Native/StorageBounds.lean)
establishes both safety if the search stops and equality if it continues.

Each value is the median **revised time / baseline time** with a 95% bootstrap
interval. Below 1 is faster. Each of 60 rounds shuffled the three implementations
and gave all three the same seed. Each sample ran 141 colliding or 920
dispersed 256-key lifecycles. All results matched. Clang used `-O3` with no LTO.
The paired ratios used 4,000 bootstrap draws.

| Lifecycle | M5 Max | Xeon |
| --- | ---: | ---: |
| Reserved, colliding | 0.946 [0.938, 0.949] | 1.016 [1.014, 1.017] |
| Growing, colliding | 0.976 [0.971, 0.980] | 1.024 [1.020, 1.027] |
| Reserved, dispersed | 1.022 [1.019, 1.025] | 1.047 [1.037, 1.058] |

Keeping the check alone cost about 20% on both collision workloads on Xeon.
Reading the next link early recovered most of that time. The measured
`925c157339` export and the final compiler's export were identical on both
hosts. `80ff433bfe` supplied the checked version without the early read.

## Reproduce the comparisons

Set `before` to a checkout of the baseline, with its Core tools built.
Run from the revised checkout. For the build comparison, use each revision's
`VIVE_PACKAGE_CORE` with a different output directory for every arm.

```sh
VIVE_PACKAGE_CORE="$before/core/.lake/build/bin/packageCore" \
  python3 benchmarks/studies/durable_kv/run.py --mode build --arms vive --build-rounds 1 --out /tmp/kv-before
python3 benchmarks/studies/durable_kv/run.py --mode check --arms vive \
  --against /tmp/kv-before/bin/vive --out /tmp/kv-after
./benchmarks/bench study benchmarks-game
./benchmarks/bench run 'hash-policy-*' --before "$before" --after . --blocks 60 --seed 342941 --out /tmp/vive-hash
core/.lake/build/bin/nativeC export ports/ffmpeg/scc/input.vive scc_words vive_probe
```

The benchmark CLI calibrates sample lengths. The three-way measurement above
used fixed counts with the same case drivers.

## Checks

The final runs below exited 0. Both machines audited 16,979 public Lean theorem
declarations and the transitive dependencies of the listed certificate readers.
Only `propext`, `Quot.sound` and `Classical.choice` occurred. The 237 names
cited by the proof reports resolved in the audit environment.

| Check | Result |
| --- | --- |
| Both machines | 81 Core and standard-library clients, 32 CPU conformance clients, 48 native observations and 9 invalid sources. Launch, cancellation, allocation refusal and the exported C ABI passed. |
| M5 Max | 3,162 Surface tests with 39 Linux-only skips. Replay, optimization stages and reduction passed. The separate brace scans proved 1,808 imported body instances and 1,733 entry graphs. |
| Linux | 42 Surface tests including the 39 skipped on the Mac. Channel replay with Clang and GCC ASan/UBSan each observed 50 communication outcomes and 14 setup refusals. |
| Linux collections | Six runs covered 672 map/set histories, 320 churn histories, dual policies, constructors and owned keys. The growth workload observed 120 reserve refusals. |
| Paired references | Draft 344, contract 356. 270 fixtures, 23 bounded oracle inputs, 58 storage programs and four Rust hosts. Chromium 153 passed 16 theme and viewport combinations, keyboard, reduced motion and offline checks. |

Apple ld rejected the original GNU symbol-wrapping flags. The macOS fault
test now redirects calls when compiling the test units. Linux still wraps
symbols at link time. On Linux the debugger fixture used system UBSan and
the ThinLTO fixture used Rust's LLD. Timed products used the ordinary Clang
drivers. Early collection runs on the exported tree needed the Lake search
path and the export's Git revision. The six successful reruns recorded both
the source and compiler revisions.
