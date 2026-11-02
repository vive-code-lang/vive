# Prepared hash-map operations

The original clients build and prune an owning map, then time probes, forked key or value traversal, or an insertion followed by a borrowed read and removal. The timers bracket the operation. Each child checks its complete output against the original frame. These studies keep the two original driver/adapter link orders.

```sh
./benchmarks/bench study hash-occupancy-reused-home-clock
./benchmarks/bench study hash-occupancy-short-tail-clock --kind keys --shape sparse257
./benchmarks/bench study hash-occupancy-linked-heap --reserve 8224 --members 65
./benchmarks/bench study hash-occupancy-frozen-operations --kind values --shape sparse257
./benchmarks/bench study hash-occupancy-shipping-operations --kind edit --shape dense257
```

A historical clock defaults to its first operation and input, keeps the original comparator and placement cells, and runs two paired blocks. Use `--all --original-order` to replay the eight admitted original block orders at one 128th of each calibrated batch. Use `--batch-divisor 1` for the original repetitions. `--history-only --all` independently regrades the original child records. The heap study takes one real live-state snapshot per original arm by default. `--all --expect-original` remeasures the six original allocator fields at every reserve hint and population.

The four-arm studies use the frozen pre-unification and post-unification Core compilers, Clang++ with libstdc++, and Rust. The historical library has forkable key and value cursors. The shipping libraries provide pair iteration, membership and edits. The shipping study uses the latter two operations. `--all --blocks 16 --seed 902941` runs the paired comparison. `--cpu` and `--sibling` select a Linux CPU and its idle sibling. Add `--out FILE` for every child duration, output size, acceptance decision and paired median.

The original target used Linux x86-64-v3, Clang 18.1.3, GNU libstdc++, glibc and Rust 1.88. The first source run builds the required Lean 4.19 compiler from the public base and the preserved Git source changes, then links the original client. The build cache defaults to `.research-cache/hash-occupancy`. Set `VIVE_HASH_HISTORY_CACHE` to share it. `prepare.py --study short-tail` prepares one historical family, and `--issuer-root` accepts source-built historical compiler directories named by their full revision. For the four-arm study, `--before-core` and `--after-core` accept prepared Core trees. Portable compiler bundles can use `--before-stdlib` and `--after-stdlib` for the two pinned shipping libraries.

## Measured on Xeon 8573C

The ten historical clocks contain 208 operation, comparator and placement cells and 4,752 original child observations. The retained programs and their source rebuilds each completed 1,664 freshly timed pairs in the original block orders. The 120 rebuilt executables matched the originals in linked code size and in the addresses and sizes of the measured entry points. Rebuilding at different paths changed data references in some linked programs.

Both historical heap cohorts reproduced all 1,008 original fields. At a reserve hint of 8,224 with 65 surviving entries, the grouped map held 541,752 requested bytes, Rust held 279,616 and Clang++ held 134,464. The live-entry chain held 674,936. The original reserve argument and the actual population are available for each snapshot. [Reserved hash backing issue](https://github.com/vive-code-lang/vive/issues/99)

Two independent 16-block runs found no repeatable 5% post-unification slowdown in the 16 held-library cells or the eight shipping-library cells. All three checked procedure code sections matched byte for byte across the two issuers with the historical source held fixed. The historical forked sparse projections took 8.2–9.0 times as long as the Clang++ map. The shipping pair iterator has a separate measurement of its occupancy cursor. [Shipping pair-iterator study](../shared_iteration/RESULTS.md) · [Cursor issue](https://github.com/vive-code-lang/vive/issues/249)

The compact qualification lists the source roles and both seeds’ ratios. The dated evidence includes each measured group, the live allocator snapshots and object comparisons. [Qualification](qualification-linux.json) · [Raw observations](../../../results/2026-11-02-history/evidence/stdlib/hash-occupancy.json.gz)
