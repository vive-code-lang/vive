# In-place selection and unstable sorting

`vector_select_nth<T:key>` places the element of the requested rank at its index. All entries to its left compare less than or equal to it; all entries to its right compare greater than or equal to it. An out-of-range index refuses before the first move. `vector_sort_unstable<T:key>` orders the entire vector. Both operations borrow live elements for comparison and move them using checked swaps. Neither allocates scratch storage. Equal keys may change their relative order. [Vector selection](../../std/order_statistics.vive) · [Vector sort](../../std/vector_sort.vive)

The algorithms share insertion sorting for short ranges and a three-way partition around a pivot that remains in a fixed slot. Until the first tie it swaps each item with the boundary and advances the boundary on a smaller key. Once a tie is found, the scan maintains adjacent smaller, equal and greater regions without revisiting the prefix. Selection gives sampled partitions a total budget of eight times the initial length, saturated to the largest word. When that budget is exhausted, medians of groups of five supply a deterministic pivot, giving O(n) worst-case comparison work. Unstable sorting scans for one monotone run before partitioning. An increasing or all-equal run is already sorted, and a decreasing run is reversed in place. On mixed input it samples up to twice the initial logarithmic depth, recurses on the shorter partition, and uses heapsort if the depth budget runs out. This bounds comparisons by O(n log n) and call-stack depth by O(log n). Structural comparison also depends on the size of the keys.

Run from `core/` after building its tools, with Lake on PATH.

```sh
CC=clang python3 bench/order-statistics/check.py
CC=gcc python3 bench/order-statistics/check.py --sanitize
```

The suite checks 19,734 word and owning-value traces, including exhaustive ternary arrays through length six, boundary ranks, invalid ranks, repeated keys, ascending, descending, organ-pipe and permuted inputs. It tests the two fallback algorithms directly from an isolated test module. The native hook gives equal-content owners distinct allocation identities and verifies the precise payload associated with each returned position. It also counts all allocations during the trace. Python independently checks the full multiset, ordering and rank partitions. Twenty-four selected traces also agree with the reference interpreter.

## Native controls

Sort the full input or select its median using Vive, Rust `sort_unstable` / `select_nth_unstable`, or C++ `std::sort` / `std::nth_element`. Each runs on words or on independently allocated two-word keys with lexicographic order. The four modes are mixed distinct words, 32 repeated ranks, already sorted words and reversed words. Sort digests fold the complete resulting sequence in reverse. Selection folds its pivot and both partitions with order-independent sums and XORs; the focused suite separately checks the exact partition inequalities and multiplicity. Every arm generates the same keys, observes every output, and releases all owning payloads.

```sh
CC=clang CXX=clang++ RUSTC=rustc python3 bench/order-statistics/measure.py \
  --out /tmp/vive-order-statistics --source-revision "$(git rev-parse HEAD)" --cpu 30
```

Timing includes construction, ordering or median selection, observation and destruction. At each of 4,096 and 65,536 entries, 24 blocks use all six arm orders four times. Each sample contains four complete lifecycles. The untimed audits count all allocations and frees separately.

[Matched release timings](RESULTS.md)

Bulk heap cases use the same word and owner fixtures. They check the max-heap relation after adopting a vector, sorted output after consuming a heap, subrange sorting and unchanged bounds on refusal. The native allocator records every original payload address and rejects any request to replace the vector backing during these operations.
