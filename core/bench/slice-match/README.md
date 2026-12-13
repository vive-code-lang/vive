# Shared slice matching

`slice_equal` compares complete sequences. `slice_contains`, `slice_starts_with`, `slice_ends_with`, `slice_strip_prefix` and `slice_strip_suffix` use the same content equality. A strip returns a shared range of the original haystack. Its pattern may alias that haystack or come from a separately owned allocation. `slice_is_sorted` reads adjacent elements using their declared order, including records that require explicit settlement. Empty patterns match either edge, and empty or singleton slices are sorted. [Whole-slice queries](../../std/slice_compare.vive) · [Pattern queries](../../std/slice_match.vive)

`slice_find` borrows the same window and key as `slice_contains`. It
returns `Some(i)` at the smallest matching index or `None` when no
element matches. The [client](../../std/tests/collections/slice_keys.vive)
checks a borrowed suffix with duplicate keys. The
[Reference proof](../../../proofs/lean/ViveProofs/Libraries/Slices/Contains.lean)
uses the same traversal invariant for both results.

The [probe](probe.vive) uses either an overlapping pattern or a separate buffer of equal keys. For a separate pattern, `strip_owned` destroys that buffer before the caller reads the returned window. `ticket_order` settles every ticket after the sortedness query or a refused allocation.

The [workload](workload.vive) shares one construction and query sequence for words and owners. It sums `data[i]` for words and `data[i][0]` for [two-word keys](../hash-set-replace/key.vive). Only the last key changes in the inversion and mismatch cases.

At the D39 compiler, both GCC 13 and Clang 18 sanitizer runs checked 11,329 stock Rust cases, 11,376 native match histories, 148 mandatory-resource histories and 109 Reference executions each. Each host checked 1,025 successful returned views, 5,466 original payload pointers and 626 nonempty overlapping pattern loans. A positive case frees a separately allocated pattern before reading the returned haystack. The checker rejects dropping a parent with a live result and returning that result under the pattern’s origin. [Conformance driver](check.py)

The finite forward scan checks each position in the requested prefix or suffix. `Match.lean` proves its interval condition, then proves the actual Reference `openSlice` returns the bounded haystack subrange and preserves both inputs and memory. [Lean proof](Match.lean)

## Rust 1.88 comparison

The timed source was `fc6ddf700f43b0a558d3fc63defb85b778a3927a`, compiled with Clang 18.1.3 and rustc 1.88 for x86-64-v3. Each program builds its data and pattern, sums the input, performs the selected operation and destroys the owners. A heap element owns two words. Its resident descriptor occupies 16 bytes in both programs. A one-element owner pattern also has a 16-byte backing allocation, which the audit counts separately from the payload.

The 64 cases cover 4,096 and 65,536 elements, words and owners, eight workloads and both executable link orders. Of 646 attempted pairs, 512 met the CPU-time and sibling-isolation thresholds. At the larger size all 16 workload/payload combinations took less time in Vive under the two-layout 5% and quartile rule. The table shows Vive time divided by Rust time at that size, first with the driver linked first and then with the kernel linked first.

| Lifecycle | Words | Owners |
| --- | ---: | ---: |
| Build, sum and drop | 0.243 / 0.242 | 0.680 / 0.668 |
| Find the last key | 0.519 / 0.738 | 0.925 / 0.914 |
| Matching prefix | 0.398 / 0.398 | 0.878 / 0.872 |
| Matching suffix | 0.444 / 0.451 | 0.876 / 0.871 |
| Last prefix element differs | 0.429 / 0.429 | 0.880 / 0.875 |
| Strip a matching prefix | 0.423 / 0.398 | 0.881 / 0.874 |
| Check sorted input | 0.738 / 0.474 | 0.709 / 0.704 |
| Check a last-position inversion | 0.744 / 0.479 | 0.711 / 0.703 |

The build, sum and drop control already favors Vive. These ratios measure whole lifecycles. From `core/`, run `python3 bench/slice-match/check.py --sanitize` for conformance. Run `python3 bench/slice-match/measure.py --out /tmp/vive-slice-match` for the digest and allocation controls, adding `--cpu <logical-cpu>` for elapsed measurements. [Paired times](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/slice-match/results/paired-rust.tsv) · [Allocation and digest records](results/allocations.tsv)

The separate prebuilt-input study measures shared queries after construction and before destruction. [Vive, Rust and C++ results](query-only/THREE_WAY.md) · [Original Vive and Rust results](query-only/README.md)
