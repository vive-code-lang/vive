# Borrowed-owner iterator branch profiles

This study counts instructions, conditional branches, simulated branch mispredictions and simulated L1 data-read misses inside three real `state_query` calls. Each borrowed owner has its own two-word allocation. The word control traverses the same order over contiguous words. Preparation and destruction run with collection disabled. Each process verifies its result against an independent ordering digest.

```sh
./benchmarks/bench study core-owner-iterator-branches
./benchmarks/bench study core-owner-iterator-branches -- --full --jobs 6
./benchmarks/bench study core-owner-iterator-branches -- --role after --kind iter_owner --common-length
```

The default scans 4,096 owners forward. Full mode adds forward, reverse and alternating scans over 65,536 owners, both sizes of the word control and both object link orders. The original two tables contain 24 original Vive/Rust and 12 candidate Vive rows. The other 36 full-mode rows measure independent Clang C++ and the two unification issuers at those same boundaries.

The measured Core input is `93f2f51a`. The original issuer is `20254fbc7`. The candidate measurement used `0d5643cf`. Its published source carrier `5e458385` changes the first unequal word from a three-way comparison to a selection of less or greater. Core embeds that library through Lean’s `include_str`, so the runner builds the candidate issuer as well as the original. The historical handoff confirmed the corresponding public sources reproduced all sixteen original linked products. Both unification issuers use the same measured workload with the by-value scalar adapter from `5b33a3790`. Rust 1.88 and Clang 18 compile the original independent control sources.

Pass `--issuer-cache DIR` to select the historical build cache. Existing compiler products can be supplied with `--original-core`, `--candidate-core`, `--before-core` and `--core`. Each directory must contain its matching `.lake/build/bin/nativeC`, Lean objects and runtime headers. Put Lean 4.19 on `PATH`. Rust defaults to the installed rustup 1.88.0 toolchain. Use `--rustc` for an explicit compiler.

Use `--role`, `--kind`, `--records`, `--mode` and `--layout` to isolate a recorded shape. `--check-only` runs its actual linked programs and verifies every digest without profiling. `--artifacts DIR` retains generated C, linked actors and raw Callgrind profiles. `--products DIR` reuses the two prepared link layouts across runs. The normal entry point caches actors under the issuer cache. `--fresh` reissues the selected products. `--report FILE` writes the individual observations and their differences from the recorded tables.

The optional common-length control changes only the two consecutive bounds tests in the post-unification borrowed-owner comparison. It checks every pair of lengths zero through four across sixteen bit patterns per side before profiling the same resident traversal. The original and controlled code both retain the lexicographic length decision after a shared prefix.
