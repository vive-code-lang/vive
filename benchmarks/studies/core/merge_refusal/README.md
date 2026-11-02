# Internal stable merge

`./benchmarks/bench study core-internal-merge-refusal` times the real private worker that merges two ranges of record indices. The default covers an immediately invalid right cursor, a valid 4,096-record merge and a source one word shorter than its requested end.

```sh
./benchmarks/bench study core-internal-merge-refusal -- --check-only --verify-first-outline
./benchmarks/bench study core-internal-merge-refusal -- --full --report /tmp/merge.json
./benchmarks/bench study core-internal-merge-refusal -- --case 4096:short-source --instructions
./benchmarks/bench study core-internal-merge-refusal -- --compare-early --full
```

The original C host allocates the records, index arrays and an independent expected destination before starting `CLOCK_MONOTONIC`. It calls the generated worker on already-owned storage, then checks the returned status and every destination word. The sentinel beyond a partial write must survive.

| Mode | Input or output boundary | Expected written prefix |
| --- | --- | ---: |
| Valid | Both input ranges and the destination fit | `n` |
| Short source | Input ends one index before the requested stop | `n-2` |
| Early refusal | Right cursor starts one index past the source | 0 |
| Short destination | Destination ends halfway through the merge | `n/2` |
| Short records | Last source index refers past the record buffer | `n-2` |

The historical group uses the pre-range issuer at `8de22534`, the released outline at `90b92d24`, forced inlining of its checked helper, and local snapshots of both owner data pointers and lengths inside that helper. `--verify-first-outline` also reissues the entire export with `4026d0cb`. The original two outlined issuers produce identical C for this input.

The second group builds `b5df8260c`, `c6014b6e7`, Clang++ and Rust. The independent native controls retain the current head index and key from each input range, refresh the head that advances, and copy the bounded remainder when one range empties. Every implementation uses the same host and refusal oracle. The full selection uses the original 24 balanced blocks, 1,024 calls per 32-record child, and 32 calls per 4,096-record child. The default takes four blocks at one eighth of those call counts.

`--instructions` measures one complete `call_merge` invocation with Callgrind. `--compare-early` adds a measured C control that returns immediately when both halves need a comparison and the right cursor already lies outside the source. The cache keeps the emitted C, objects, linked executables and profiles for inspection. The captured Linux builds used Clang 18.1.3, Rust 1.88.0 and x86-64-v3.

[Original 960 observations](../../../../core/bench/optimizer/value-ranges/results/merge-refusal.tsv) · [Two-seed Xeon results and control](../../../results/2026-11-02-history/evidence/optimizer/merge-refusal.md)

[First failed source read](https://github.com/vive-code-lang/vive/issues/254)
