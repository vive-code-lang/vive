# Prepared slice equality splits

These five studies traverse a prepared slice of words or owned two-word records using the first element as the held equality key. The unique input has one separator at the start. The repeated input has a separator every four elements. Construction and disposal happen outside the clock. The result includes every produced segment length and the input size.

| Study suffix | Comparison | Original cells |
| --- | --- | ---: |
| `resident-clock` | The generic cursor, direct resident equality, hoisted and reborrowed comparison against Rust | 48 |
| `public-clock` | The public equality operation, generic cursor and matched Rust call forms | 32 |
| `held-clock` | Held versus probed keys, with the equivalent counted and pure Rust predicates | 48 |
| `clang-clock` | The public direct operation and Clang++ `std::views::split` | 8 |
| `prefix-clock` | A borrowed-prefix scan, its predecessor and Clang++ at both separator densities | 32 |

Prefix the suffix with `stdlib-split-equality-`. The default clock runs one word and one owning case in about 2.2 seconds after the source build on the qualification Xeon. The original mode runs every 4,096- and 65,536-element placement with eight admitted pairs and a 175 ms per-arm target. Each layout links the worker on the opposite side of the common clock object. The sampler records the pilot, both orders of every offered pair, independent CPU/wall and sibling observations, and the full checked digest.

```sh
./benchmarks/bench study stdlib-split-equality-prefix-clock --cpu 60
./benchmarks/bench study stdlib-split-equality-prefix-clock --events regrade
./benchmarks/bench study stdlib-split-equality-held-clock --events instructions --original
./benchmarks/bench study stdlib-split-equality-prefix-clock --edition frozen --original --target-ms 35 --cpu 60
./benchmarks/bench study stdlib-split-equality-prefix-clock --edition frozen --events placement --original --target-ms 35 --cpu 60
```

Use an available Linux x86-64 physical core and keep its sibling idle. `--case`, `--size`, `--layout`, `--seed` and `--artifacts` narrow or retain a run. `--events build` prepares and checks every actor on nine input sizes. `--events instructions` collects the original `state_query` interval with Valgrind. `--events regrade` recomputes the historical tables from the original individual processes. The frozen edition compares pre- and post-unification Core with Clang++ and Rust on the same prepared input. Its placement control relinks the real workers at four common address residues and checks every timed instruction byte.

The source builder uses the public checked graph and the original authored controls in this module. Each historical treatment resolves the actual private traversal inside its emitted C unit using the original Lean resolver. The normal build uses Linux Clang 18, Clang++ with libstdc++, Rust and Lean 4.19. Supply `--cc`, `--cxx`, `--rustc`, `--lake` or an existing source-built `--issuer ROLE=CORE` when those tools live elsewhere. [Measured comparisons](../../../results/2026-11-02-history/split-equality.md)
