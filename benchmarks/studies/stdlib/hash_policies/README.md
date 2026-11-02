# User-defined hash policy instructions

These profiles count a complete map or set history with an owned, user-defined hash salt. The rotating hash disperses 4,096 word keys. The constant hash forces all 256 keys into one digest. Each program inserts and offers a duplicate for every key, reserves another `n + 37` slots, looks up and extracts every key, fingerprints the retained salt and destroys the collection. Map values are individually owned allocations.

The original C driver starts Callgrind immediately before the history call and stops it immediately afterward. The input parser, result printing and Python controller sit outside this interval. The receiver independently calculates every digest. On Linux x86-64, use Clang/Clang++ 18, Boost 1.83 headers, Rust 1.88, Valgrind with its headers and Lean 4.19.0. Run the initial and frozen Core builds once or point the receiver at existing ones.

```sh
./benchmarks/bench study hash-policy-clang-instructions
./benchmarks/bench study hash-policy-unification-instructions --full --functional
./benchmarks/bench study hash-policy-initial-instructions --history
```

| Study | Source and controls | Full selection |
| --- | --- | --- |
| `hash-policy-initial-instructions` | Source 7b4ae56b, Core 4a39709f, Rust 1.88. Seed 23. | All ten recovered initial rows, including the four printed in the original README. |
| `hash-policy-capacity-instructions` | Source e2d4c4c9 and Rust. Seed 17. | Eight map/set rows with lazy or reserved construction. |
| `hash-policy-clang-instructions` | Report 39bd396e on the 5f1f3995 C++ source. GNU standard node tables and Boost flat tables. Seed 17. | The same eight map/set rows across all three implementations. |
| `hash-policy-dense-instructions` | Earlier 3b650738 and dense e69aebe3 libraries on Core 3b8caf05 with both Clang controls. | Eight rows from the original dense qualification. `--history` also shows its separately recorded 384-process elapsed results. |
| `hash-policy-unification-instructions` | Dense library e69aebe3 held fixed across historical 3b8caf05, pre-unification b5df8260 and post-unification c6014b6e, plus the Rust, GNU node and Boost flat controls. | Eight matched rows across six implementations. |

The recorded e2d4c4c9 and 39bd396e issuer inputs have the same compiler, embedded library and runtime Git contents as 3b8caf05. The unified frontend accepts the original three procedure modules after removing the retired standalone `import storage` declaration. The hash and table procedures remain the original published source. The C++ driver gives `reserve` the new total capacity, matching Vive's additional-capacity operation.

The five instruction studies each default to two complete profiles. The initial Rust control uses its original `-Cpanic=abort` setting. The other historical Rust builds use their original unwind setting. `--check-only` grades their results without collecting instructions. `--functional` also grades the original 672 inputs per implementation. `--work DIR` retains the raw Callgrind files and a numerical report for `callgrind_annotate`. `--stage-only --repo PATH` restores sources from an ordinary Git clone. `--initial-core`, `--historical-core`, `--before-core` and `--after-core` accept the corresponding prebuilt `core/` directories. `--history` reads the recovered original figures on any host. The unification history view displays the recorded frozen-compiler comparison.

The eight `hash-policy-{map,set}-{rotate,collision}-{grow,reserved}` native cases measure elapsed time. The historical dense-chain table reports an earlier 12-block elapsed comparison. The checked intervals above supply a separate instruction measurement. [Original study](https://github.com/vive-code-lang/vive/blob/3df39c6448f7082c0f718d6d5d904fb2950230ff/core/bench/hash-bound/README.md)


Run `./benchmarks/bench study hash-policy-chain-order` to count real key comparisons for the reserved 256-key collision set. It compares insertion at the tail or head with order-preserving or reversing rehash, and measures two finite controls for the checked traversal. `--full --functional` exercises every original shape and grades all 672 ordinary inputs per provider. [Results and diagnosis](RESULTS.md)
