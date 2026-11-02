# Hash-table representation experiments

The original experiment compared four candidate representations for user-defined hash policies. Each map or set builds 4,096 dispersed keys or 256 colliding keys, observes lookups, edits or removes entries, and drops the remaining table. Each history runs once with lazy growth and once with its complete requested capacity. The Callgrind marker surrounds the whole history.

Run one candidate with its historical compiler, both unification compilers, the selected dense library, and the Rust, GNU C++ node, and Boost C++ flat controls.

```sh
./benchmarks/bench study hash-policy-precursor-grouped-instructions
./benchmarks/bench study hash-policy-precursor-stable-instructions --full --functional
```

The default measures the reserved dispersed map and full-collision set across nine programs. It took 1.03–1.04 seconds with a warm cache on the Xeon Platinum 8573C. Use `--full` for all eight shapes, `--functional` for 672 ordinary outputs per program, and `--work DIR` to keep each marked profile. `--history` reads the original observations. `--stage-only` restores the source closure. Compiler and toolchain options match the other marked policy studies. [Build and toolchain instructions](../hash_policies/README.md)

| Study suffix | Historical representation | Reserved dispersed set Ir | Reserved full-collision set Ir |
| --- | --- | ---: | ---: |
| `chains-instructions` | `dbb69e390` indexed values in dense bucket chains | 1,911,244 | 2,329,174 |
| `grouped-instructions` | `78b125fe4` coalesced equal-home shifts after removal | 2,003,773 | 1,575,697 |
| `stable-instructions` | `f1c286b79` preserved chain order through reservation | 2,093,062 | 1,229,942 |
| `trial-17d-instructions` | `17d98304d` probed maps by the stored digest | 1,907,647 | 1,971,852 |
| Selected in every study | `e69aebe3` dense key-first layout | 2,095,070 | 1,099,382 |

The selected dense layout reduced instructions on the colliding set in all four comparisons. On the dispersed set it used between 0.1% and 9.8% more instructions. The historical compiler was `3b8caf05`. Pre-unification `b5df8260c` and post-unification `c6014b6e7` produced identical instruction counts for each of the 32 candidate shapes and every selected-library shape. The separate chain-order and checked-slot studies isolate the corresponding costs in the selected library. [Selected-library controls and open issues](../hash_policies/RESULTS.md)

The original experiment retained the candidate, GNU node and Boost flat instruction counts. Source builds reproduced all 96 cells exactly and passed 24,192 functional outputs across the four nine-arm studies. The candidate directories kept their numerical reports. The selected dense directory also kept executable programs and raw profiles, which independently reproduced all 32 cells in its earlier/dense/GNU/Boost comparison. [Original observations](original.json) · [Source-built and original-program observations](qualification.json.gz)

Two candidate source commits are public. The two experimental commits are reconstructed from their original scoped Git diffs on public `dbb69e390`. A fresh public-only store reproduced all 20 source inputs byte for byte. The post-unification build removes the retired storage import before issuing the same programs. [Source roles](sources.json) · [Grouped shifts](grouped.patch) · [Stored digest](trial-17d.patch)
