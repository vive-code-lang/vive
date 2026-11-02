# Reference release with a total proof

This study compiles the original Lean workload against three historical reference disposers. The baseline is the partial recursive disposer at `c331b777`. The first total implementation at `af391c04` carries a membership proof for each iterated value. The direct implementation at `419af4f9` folds over the same children. Both comparisons use the partial implementation as their timing baseline.

```sh
./benchmarks/bench study core-reference-disposer-proofs -- --cache /tmp/vive-disposer
./benchmarks/bench study core-reference-disposer-proofs -- --full --cpu 72 --sibling 73 --report /tmp/disposer.json
```

The default times a record of eight nested resource pairs in four balanced process pairs per implementation. `--full` runs the original record, buffer, compact and indexed shapes with 24 accepted pairs each. The value is constructed before the timed region. Each repetition changes the starting memory, disposes the entire aggregate and contributes to an independently retained digest. The report preserves both process orders, all offered samples and sibling busy ticks, and records nativeC’s ELF and text sizes separately. Use `--selection direct` or `--shape buffer4096` to isolate a comparison. `--check-only` verifies the digests without reporting elapsed samples.

The paired pre/post-unification `core-reference-disposer` study uses its own selected issuer roles. [Original workload and raw observations](https://github.com/vive-code-lang/vive/tree/419af4f96da48be3b3199787093df02e57f634c7/core/bench/resource/fault-stack/timing)

`--full --instructions --artifacts /tmp/disposer-profiles` counts guest instructions in two original `runOne` calls per shape, the warmup and one measured release. The program keeps the same aggregate size, changes its memory state, and checks the resulting digest across all roles. The profile omits aggregate construction and output. This diagnostic and the elapsed release clock report separate units.

Full selections also issue the original `fault_stack` and `unwind_choice` application procedures with all three compilers. The latter owns either a foreign file or a heap allocation. Both controls compare the complete generated C units separately from the reference execution clock and the nativeC image.

[Original and fresh measurements](../../../results/2026-11-02-history/evidence/research/core-reference-disposer-proofs.md)
