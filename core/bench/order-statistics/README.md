# In-place selection and unstable sorting

`vector_select_nth<T:key>` places the element of the requested rank at its index. All entries to its left compare less than or equal to it; all entries to its right compare greater than or equal to it. An out-of-range index refuses before the first move. `vector_sort_unstable<T:key>` orders the entire vector. Both operations borrow live elements for comparison and move them using checked swaps. Neither allocates scratch storage. Equal keys may change their relative order. [Library source](../../std/order_statistics.vive)

The algorithms share insertion sorting for short ranges and a three-way partition around a pivot that remains in a fixed slot. Selection budgets the total number of elements scanned by sampled partitions. When that budget is exhausted, medians of groups of five supply a deterministic pivot, giving O(n) worst-case comparison work. Unstable sorting samples up to twice the initial logarithmic depth, recurses on the shorter partition, and uses heapsort if the depth budget runs out. This bounds comparisons by O(n log n) and call-stack depth by O(log n). Structural comparison also depends on the size of the keys.

Run from `core/` after building its tools, with Lake on PATH.

```sh
CC=clang python3 bench/order-statistics/check.py
CC=gcc python3 bench/order-statistics/check.py --sanitize
```

The suite checks 19,734 word and owning-value traces, including exhaustive ternary arrays through length six, boundary ranks, invalid ranks, repeated keys, ascending, descending, organ-pipe and permuted inputs. It tests the two fallback algorithms directly from an isolated test module. The native hook gives equal-content owners distinct allocation identities and verifies the precise payload associated with each returned position. It also counts all allocations during the trace. Python independently checks the full multiset, ordering and rank partitions. Twenty-four selected traces also agree with the reference interpreter.
