# Transfer word ranges across separate buffers or sibling views

These cases time a swap or an overlapping copy of 64-bit words after the input buffers have been filled. The interval includes the range checks and transfer. Each call creates fresh buffers and drains them after the clock stops. [Core operations](../../../../../core/std/slice_range_transfer.vive) · [Timer and checks](../std_slice_common/README.md)

From the repository root, use `std-slice-ranges-word-overlap-right` for the default case or a quoted pattern for all four. [Suite setup](../../../../README.md)

```sh
./benchmarks/bench check 'std-slice-ranges-word-*'
./benchmarks/bench run 'std-slice-ranges-word-*'
```

## Choose a buffer layout

Ranges below are half-open word indices. For a swap, one unit is a pair of exchanged words. For a copy, it is one destination word. [Inputs and expected digests](workload.cpp) · [Units per call](case.toml)

| Case suffix | Buffers | Timed operation | Units per call |
| --- | --- | --- | --- |
| `separate` | Two of 128 words each | Swap `left[16..80]` with `right[32..96]`. | 64 |
| `siblings` | One of 128 words | Swap `[0..48]` with `[80..128]`. | 48 |
| `overlap-left` | One of 256 words | Copy `[32..224]` to `[16..208]`. | 192 |
| `overlap-right` | One of 256 words | Copy `[16..208]` to `[32..224]`. | 192 |

The overlap cases move the same number of words by 16 positions in opposite directions. Each destination must receive the original source values, including where the ranges overlap. C++ uses `std::memmove` for copies and `std::swap_ranges` for swaps. Rust uses `copy_within` and `swap_with_slice`. [C++ control](../../../../../core/bench/slice-range-transforms/cost.cpp) · [Rust control](baseline.rs)

Before timing, the harness checks a digest that encodes whether the transfer succeeded and folds in every word of both buffers, including the untouched prefixes and suffixes. It also checks a refused swap between overlapping ranges `[0..5]` and `[3..8]` in one eight-word buffer. [Timed client](timed.vive) · [Transfer cases](../../../../../core/bench/slice-range-transforms/ranges.vive) · [Original workload and evidence](../../../../../core/bench/slice-range-transforms/README.md)
