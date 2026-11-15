# Compiler scaling on Apple M5 Max

This study compares the shipping compiler at `eb9cc3765` with `17be3f8f9`. The catalog contains 36 frozen exports and 117 native workloads. Both compiler arms used the same sources, grants, Clang flags and host.

## Compiler time and peak memory

The stage clock excludes process startup. Each cell gives the median of five paired blocks. Peak RSS covers the whole compiler process running that case, including the Lean runtime and input loader.

| Compiler operation | Input size | Before, ms | After, ms | Before, MiB | After, MiB |
|---|---:|---:|---:|---:|---:|
| Resolve chained aliases | 512 | 193.419 | 0.461 | 18.0 | 18.2 |
| Admit inline record layouts | 512 | 56.064 | 0.274 | 18.5 | 18.7 |
| Admit repeated child fields | 18 | 81.176 | 0.119 | 17.5 | 17.8 |
| Parse named locals | 1,024 | 404.790 | 0.704 | 18.4 | 18.6 |
| Check a wide frame | 1,024 | 83.743 | 2.230 | 31.0 | 23.1 |
| Check generic growth | 256 | 59.489 | 1.678 | 18.9 | 19.2 |
| Prove independent byte bounds | 256 | 61.902 | 1.263 | 30.0 | 20.4 |
| Propagate a terminal formal write | 1,024 | 88.907 | 0.484 | 9.5 | 9.3 |
| Retain a read-only formal chain | 1,024 | 0.156 | 0.149 | 9.2 | 9.2 |
| Find joins with a long shared tail | 4,096 | 55.791 | 3.570 | 10.2 | 12.5 |
| Find joins with a short shared tail | 4,096 | 1.634 | 3.491 | 10.2 | 12.2 |
| Discover nested loop regions | 512 | 9.594 | 4.904 | 14.6 | 14.5 |
| Render roots with a shared helper chain | 64 | 41.224 | 42.226 | 19.2 | 19.7 |

Launching all 36 cold export commands took **625.5 → 705.5 ms** per randomized block (+12.8%). The saved samples cover every export individually.

## Packages and rebuilds

Package checks include manifest resolution, admission, cache and process startup. The memory sampler sums RSS of the driver and live children every 3 ms. It can miss brief peaks and counts shared pages in each process. Each shape has three independently populated caches per arm.

| Package graph or edit | Before, ms | After, ms | Before, MiB | After, MiB |
|---|---:|---:|---:|---:|
| 32-package chain, cold | 132.5 | 101.0 | 69.7 | 69.8 |
| 128-package chain, cold | 624.3 | 169.6 | 74.7 | 73.1 |
| 128-package chain, noop | 59.1 | 59.1 | 27.2 | 23.9 |
| 128-package star, cold | 196.7 | 182.0 | 989.7 | 999.0 |
| 128-package star, noop | 72.3 | 57.4 | 27.0 | 24.1 |
| 32 roots importing 32 common files | 55.5 | 34.5 | 46.1 | 46.6 |
| 128 roots importing 128 common files | 407.0 | 56.8 | 53.3 | 53.9 |

Changing a private ranking helper and relinking its package took **185.6 → 187.2 ms** median across 16 paired edits. Each edit toggled the independently observed winning index. These rows measure wall time through the shipping package driver.

On the independent 256-way join, the checker retained identical printed SSA and used **66.5 → 46.9 MiB** peak RSS. The cold check took 112.8 → 41.6 ms. Each branch replaced one of 256 live words.

The 64-root shared-body batch emitted 944,384 bytes. A single cold observation used 28.8 → 20.5 MiB and took 56.3 → 71.0 ms.

The 64-root separate-body batch emitted 38,720 bytes. A single cold observation used 24.5 → 20.6 MiB and took 27.3 → 27.6 ms.

## Optimization coverage and native runtime

All 36 frozen C files matched byte for byte. The independent comparison inspected 540 workers, 598 access decisions and 549 loop profiles. All earlier ordinary, guarded and full bounds proofs survived. The SSA and complete loop reports matched. Eight-root and 64-root embedded and external batches also matched, including failure cleanup.

All 117 native workloads passed their cross-language result checks with Apple Clang and Rust. Across cases the median paired after/before ratio was **1.000×**. Per-case medians ranged from 0.916× to 1.254×. The suite records nine randomized blocks per case. Two short/variable cases also ran 23 blocks with a fresh seed.

- defradb-ordering-two measured 0.988× after/before, with a paired 95% interval of 0.979–1.015.
- hash-set-owned-grow-after-power-of-two measured 1.025× after/before, with a paired 95% interval of 0.989–1.047.

The package fixtures ran both linkage modes with separately built libraries. The entries below give native nanoseconds per read or ranking decision.

| Native workload | No ThinLTO, before → after | ThinLTO, before → after |
|---|---:|---:|
| vive_direct_read | 2.33 → 2.32 | 1.43 → 1.41 |
| vive_guarded_read | 2.32 → 2.32 | 1.39 → 1.39 |
| rank-2 | 15.74 → 15.52 | 15.54 → 16.17 |
| rank-16 | 101.50 → 101.61 | 102.92 → 102.41 |

## Delivered algorithms

Type admission resolves parsed alias bodies once, indexes record references and inline layout dependencies, and checks generic growth with strongly connected components. Structural permissions visit each reachable instantiated type once within a query. Shared semantic obligations reuse the computed call substitution and keep their original diagnostic witnesses.

A package unit shares its source snapshot across manifest roots. The driver visits manifests iteratively, versions direct dependency environments, detects changes to previously observed contracts, and admits independent packages without loading unrelated procedure interfaces. Explicit dependencies, namespace conflicts, method bindings and vocabulary changes still receive full resolution when needed.

Checked frame states use point occupancy queries and shared machine-word chunks. Unwind consumers enumerate live owners in destructor order. SSA joins share predecessor lists, a common definition and per-edge overrides. Forwarding follows unchanged edges without saving intermediate frame rows. Equality propagates to subscribed joins. The checker indexes typed operands and projected places, propagates last-use parents by incidence, and certifies universal loan-root coverage. A sorted boundary sweep validates literal and symbolic byte windows, with source-order conflict recovery.

The optimizer shares demand indexes and tests each retained gap against every relevant edge. Wide projections return certified answers for the requested access and replay supporting states on demand. Dominators, natural-loop aggregates, formal retention and recursive effects use graph traversal. Integer affine legality streams conflict problems, preserves integer tightening and the original proof order, and retries unresolved systems with strongest-row normalization and sparse elimination.

Batch exports share checked root and layout information, stage completed products, and publish them after cross-root validation. The table listing executes checked rows in order into a provisional sink. Surface inference wakes affected callers, and automatic call planning folds a singly used copyable leaf into its shared caller when the fused frame fits.

## Evidence limits

The finite comparison covers the current catalog, package fixtures and generated stress cases on this M5. The hardware timings and peak RSS describe these workloads. General source-linear RAM still has open obligations for exponential generic instance materialization, simultaneous wide control-flow join states, fully expanded package images and independently specialized root contexts. The dense bounds path retains certified answers for requested sites and replays other projections on demand. An inspection asking for all matching projections can still expand substantially. Shared workers retain root-specific plan and calling-convention decisions. Peak RSS does not count scratch bytes. Shared output can lower peak memory while increasing filesystem work.

The private archive contains samples, clocks, product sizes, decisions, controls and the qualification drivers. Restore it with `python3 scripts/artifacts.py restore compiler-linear-20261114 --from release`. The archived reproduction notes identify the earlier input generators, toolchain and separate timing boundaries. [Scaling design](../../../docs/research/compiler-scaling-design.md) · [Baseline audit](../2026-11-14-compiler-scaling/README.md) · [Raw measurements](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/compiler-linear-20261114.tar.gz)
