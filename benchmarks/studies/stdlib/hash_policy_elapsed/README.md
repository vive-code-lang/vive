# Resident hash-policy timing

The two frozen Vive compilers took within 0.5% of each other on every measured history. The dense e69aebe3 library took 23–56% less time than the earlier 3b650738 library across the eight original shapes. The source-built four-arm schedule reproduced the original task order, and the original raw rows reproduce its published bootstrap intervals exactly.

```sh
./benchmarks/bench study hash-policy-historical-elapsed
./benchmarks/bench study hash-policy-frozen-elapsed --full --cpu 2
./benchmarks/bench study hash-policy-historical-elapsed --history
```

The original C clock calls the checked map or set, including construction, duplicate offers, growth, lookup, extraction and destruction. Each process executes four warm histories. It then times 48 more histories with `CLOCK_MONOTONIC_RAW` and prints their final digest. Startup precedes the clock. Each call must succeed, and the receiver independently computes the expected digest.

The quick selectors exercise a reserved 4,096-key dispersed map and a reserved 256-key colliding set for one balanced order cycle. `--full` runs all eight shapes in 12 blocks. `--work DIR` saves the block observations and per-shape paired intervals. `--check-only` grades each selected executable with four warm calls and one measured call. `--build-only` prepares programs without timing, and `--stage-only` restores the required public sources. Linux x86-64, Clang/Clang++ 18, GNU standard library headers, Boost 1.83 and Lean 4.19.0 reproduce the original toolchain. The six-arm selection also uses Rust 1.88. Existing `core/` builds may be supplied with `--historical-core`, `--before-core`, and `--after-core`. [Original library study](https://github.com/vive-code-lang/vive/blob/3df39c6448f7082c0f718d6d5d904fb2950230ff/core/bench/hash-bound/README.md)

## Measured elapsed ratios

Each cell spans the two seed-specific medians of paired elapsed ratios on an Intel Xeon Platinum 8573C. Values above one mean the numerator took longer. The earlier/dense library comparison uses the historical 3b8caf05 issuer. The frozen comparison uses identical e69aebe3 library bodies on b5df8260 and c6014b6e.

| History | Construction | Dense / earlier | After / before | After / Rust | After / GNU node | After / Boost flat |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| rotate map | lazy | 0.440 | 1.001–1.005 | 0.857–0.863 | 0.566–0.572 | 0.828–0.833 |
| rotate map | reserved | 0.634 | 0.998 | 1.445 | 0.695–0.697 | 1.356–1.359 |
| constant map | lazy | 0.772–0.774 | 1.000 | 1.242–1.245 | 1.683–1.688 | 1.579 |
| constant map | reserved | 0.770–0.771 | 1.000–1.002 | 1.427–1.430 | 1.990–1.995 | 1.728–1.749 |
| rotate set | lazy | 0.550 | 1.000–1.005 | 1.624–1.637 | 0.810–0.811 | 1.765–1.767 |
| rotate set | reserved | 0.625–0.627 | 1.001–1.005 | 2.064–2.066 | 0.862–0.864 | 2.264–2.265 |
| constant set | lazy | 0.768–0.770 | 0.999–1.000 | 1.057–1.061 | 1.939–1.945 | 1.779–1.794 |
| constant set | reserved | 0.764–0.765 | 1.000–1.003 | 1.208–1.210 | 2.186–2.187 | 1.998–2.013 |

The original archived programs repeated the 384-process schedule. Source-built programs ran two 384-process historical schedules and two 576-process frozen schedules. These five full cohorts checked 2,304 final process digests and timed 110,592 complete histories. Each fresh group ran on CPU 84 with zero busy ticks on sibling 85. The source-built quick runs took 0.65 s and 1.14 s, respectively, including the controller. The earlier study used CPU 34 on the same Xeon model. [Original raw observations](original.json.gz) and [fresh observations, admission records and intervals](qualification.json.gz)

The reserved collision set took 2.19× GNU node elapsed time across both fresh seeds. Its separate marked diagnosis measured how insertion order and live-slot checks change instruction counts. The reserved rotating set took 2.06–2.07× Rust and 2.26–2.27× Boost flat. The collision controls have limited effect on that dispersed workload. [Marked diagnosis](../hash_policies/RESULTS.md) [Collision-chain order #240](https://github.com/vive-code-lang/vive/issues/240) [Checked directory bounds and slot liveness #241](https://github.com/vive-code-lang/vive/issues/241) [Other hash operation costs #127](https://github.com/vive-code-lang/vive/issues/127)
