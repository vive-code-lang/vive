# Set layout and query order

These set-only runs used logical CPU 60 on the same f89 host, the release compiler and headers from [8d1aa9d](https://github.com/vive-code-lang/vive/tree/8d1aa9de2b8eec96ae1b92e5ccc8ba2e0656610a/core), and the same Clang/Rust flags as the [five-workload release measurement](../README.md). Ratios are medians of within-block elapsed-time ratios. Each sample runs eight complete lifecycles.

## Growth policy

Four executables ran once in every block. Each workload saw all 24 possible execution orders once, shuffled with seed 20261026. The driver checked every digest. Separate audit builds counted all 12,289 or 196,609 payloads and balanced frees in all 16 cases. The Rust binary came from the canonical release run. [384 timing rows](growth-timings.tsv) · [Allocation counts](growth-allocations.tsv)

- `release` is the unchanged 8d1aa9d timed binary. It starts at four slots and quadruples when full.
- `double` changes the one growth instruction from `mul next_cap cap 4` to `add next_cap cap cap`. It uses the same reserve policy, tables and checked compiler.
- `previous` uses the [map-backed set at 53a1395](https://github.com/vive-code-lang/vive/blob/53a1395/core/std/owned_hash_set.vive), compiled with the same compiler and allocator header as the new set.

| Records | Capacity | Release/double | Release/previous | Release/Rust |
|---:|---|---:|---:|---:|
| 4,096 | Grow | 0.823 | 0.532 | 0.817 |
| 4,096 | Reserve | 0.998 | 0.754 | 1.096 |
| 65,536 | Grow | 0.820 | 0.676 | 0.867 |
| 65,536 | Reserve | 1.002 | 0.811 | 1.042 |

Fourfold growth saved about 18% against doubling at both sizes. In reserve mode neither growth path ran. The new layout still saved 25% at 4,096 and 19% at 65,536 against the old set. With two heads per dense slot, the set never needs a chain node allocation. It does rehash every key when growing.

A separate checked prototype used eight fingerprint lanes per metadata word and dense keys. In its 24-block CPU34 screen its set/Rust ratios were 0.906/1.152 at 4,096 and 0.866/0.936 at 65,536 (grow/reserve). Its 65,536 reserved result was faster than the selected chain. It required group probing, tombstones, same-size rebuilds and two index widths. We chose the chain for its simpler deletion and rollback and its smaller measured deficit at 4,096 reserved. The CPU34 rows label the grouped prototype `candidate`, the earlier two-head chain with doubling `corrected-n2`, and the previous map-backed set `corrected-canonical`. The run used Clang 18 and the allocation-preserving runtime. [CPU34 raw samples](grouped-timings.tsv)

## Permuted lookups and takes

The canonical trace looks up and removes keys in insertion order. This run keeps the keys, hash, duplicate attempts, miss and operation counts fixed. Successful probes visit `(2654435761*i + 109) mod n`; takes visit `(2246822509*i + 24690) mod n` for even `i`. An independent model advanced positions by addition and checked that the walks cover every intended key exactly once. The resulting digests differ from the canonical trace. All four implementations matched both new digests, and all 16 allocation audits balanced. The previous Vive set and release set were compiled with the same checked compiler and runtime.

Each case used the 12 even permutations of four executables, shuffled with seed 20261026. Each app ran three times in each position and preceded every other app six times. The raw rows call the release set `dense` and the previous set `stock`. [Workload diff](shuffled-workload.patch) · [192 samples](shuffled-timings.tsv) · [Allocations](shuffled-allocations.tsv) · [Environment and oracle digests](shuffled-environment.json)

| Records | Capacity | Release/C++ | Release/Rust [IQR] | Release/previous |
|---:|---|---:|---:|---:|
| 4,096 | Grow | 0.467 | 0.885 [0.846–0.920] | 0.575 |
| 4,096 | Reserve | 0.500 | 1.101 [1.087–1.150] | 0.797 |
| 65,536 | Grow | 0.477 | 1.113 [1.079–1.133] | 0.932 |
| 65,536 | Reserve | 0.490 | 1.234 [1.212–1.255] | 1.030 |

The improvement on the large ordered trace did not carry over in full. With permuted lookups and takes, the growing set took 11% longer than Rust, and the reserved set took 23% longer. The reserved set also took 3% longer than its map-backed predecessor on this trace. The new set beat C++ in all four cases.

## Borrowed probes

The current set compares each resident through `ref.eq`. A successful take moves the resident once the predecessor link is known. This comparison compiles the prior take/compare/put source and the current set with the same released compiler, runtime and flags. The Rust and C++ controls use the same ordered and permuted operations. Each case uses all 24 method orders and eight complete lifecycles per sample.

```sh
git show f54b0c8:core/std/owned_hash_set.vive > /tmp/vive-set-previous.vive
CC=clang CXX=clang++ RUSTC=rustc python3 bench/owned-collections/set-diagnostics/measure.py \
  --out /tmp/vive-set-probes --previous-set /tmp/vive-set-previous.vive \
  --previous-revision f54b0c8 --source-revision "$(git rev-parse HEAD)" --cpu 30
```
