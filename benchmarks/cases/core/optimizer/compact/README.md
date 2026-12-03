# Owned-buffer run compaction

`compact` takes an immutable count header and 4,096 payload words. Each timed call allocates a private copy, compacts consecutive equal words in place, folds the surviving words in reverse into a 64-bit digest, and frees the copy. For example, the payload `7, 7, 2, 7` compacts to `7, 2, 7`. The C++ and Rust controls use `std::unique` and `Vec::dedup`. [Implementations and controls](../../../../../core/bench/optimizer/holdout/README.md)

| Selector | Generated length of each run |
| --- | --- |
| `compact-mixed` | 1–7 words |
| `compact-long` | 1–127 words |

The seeded generator truncates the last run to fill the payload. Both shapes report time per **input word**, so the denominator is 4,096 even when few words survive. Generation and the independent reverse scan happen before timing. The driver compares the full digest and the caller's buffer, including on malformed counts, and exercises null arguments. The separate holdout also injects allocation failure. [Case definition](case.toml) · [Driver and oracle](workload.cpp) · [Allocation failure check](../../../../../core/bench/optimizer/holdout/check.py)

From the repository root, use the [suite](../../../../README.md) to compare the two run distributions.

```sh
./benchmarks/bench check 'compact-*'
./benchmarks/bench run 'compact-*'
```

The [original generator](../../../../../core/bench/optimizer/holdout/driver.c) and [paired Linux measurements](../../../../../core/bench/optimizer/holdout/compact-linux.tsv) document the earlier holdout.
