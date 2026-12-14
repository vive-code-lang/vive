# Sorted VecDeque search and shared runs

A sorted deque can be searched through a shared view. [The workload](workload.vive) selects its bounds and search workers from two modules.

```vive
import std.owned_deque (Deque, deque_lower_bound, deque_upper_bound)
import std.deque_search (deque_binary_search)
```

`deque_lower_bound` returns the first index with a value at least as large as the key. `deque_upper_bound` returns the first index with a larger value. `deque_binary_search` returns the first equal index and a found flag, or the insertion index on a miss. The key may be a reference to a resident of the same deque. The requirement `T:ord` compares its declared priority fields, including records with payloads that require explicit settlement. [Search](../../std/deque_search.vive) · [Ring operations](../../std/owned_deque.vive) · [Rust method mapping](results/rust-methods.tsv)

`deque_runs` returns two read-only descriptors in logical order. Each names a physical start and a length and is anchored to the originating deque reference. `deque_run_len` reports a run's length. `deque_run_get` validates an index and borrows the original element. Opening the runs costs constant time and no allocation. A descriptor cannot be forged, paired with a different parent or kept live while its parent is mutated. Rust's `as_slices()` exposes ordinary slices; Vive exposes these checked descriptors.

The selected search opens one shared indexed-storage view, obtains the ring geometry once and compares the first element after the physical break when the second run exists. It then searches one contiguous physical interval using checked slot borrows. Upper and lower bounds share the same midpoint loop; the final physical index is translated back to a logical index. The Lean model proves the sorted partition, the two-run choice, physical index bounds, translation and the Reference operation that borrows the original resident. Its premises include valid ring geometry and a stable ordering. The native emitter and allocator remain outside that proof. [Proof](Search.lean)

On both sanitizer hosts, 4,163 stock Rust search cases, 4,984 native allocation/settlement histories and 84 Reference executions passed. Each host checked 86,420 original resident pointers and 2,838 adjacent equal-key cases across a physical wrap. The run suite separately matched 1,888 actual Rust `as_slices()` cases, 2,568 native histories and 39 Reference executions. It joined 614 successful borrows to the original payload and physical index and checked four lifetime or privacy refusals. [Search conformance](check.py) · [Run conformance](runs.py) · [Resident address observer](audit.c)

## Caller comparisons and predicates

For fixed comparisons sorted from Less through Equal to Greater, the
[checked search proof](../../../proofs/lean/ViveProofs/Libraries/Authored/DequeProtocol/Family.lean)
gives the exact duplicate rule. If the first resident of the second run
compares Equal, its index wins. Otherwise the last match wins. If no
resident matches, the position counts those that compare Less. A predicate
that is true on a prefix returns the length of that prefix. These results
cover the full sequence of checked calls on a valid ring. Stateful callbacks
below are tested against Rust.

Open a search with `deque_binary_search_by` and call `deque_search_probe` to borrow its next resident. The comparison runs in the caller, so it can read a field, compute a key or consult caller state. After releasing the resident borrow, pass Less, Equal or Greater (0, 1 or 2) to `deque_search_answer`. For a partition point, pass the caller's Boolean predicate to `deque_partition_answer`. When no probe remains, `deque_search_result` returns the logical position and found flag. The search and its pending comparison both borrow the originating deque. A search cannot resume on another deque. [Example client](by.vive) · [Static refusals](by-refusals.py)

A wrapped search first probes the first resident of the second run. An equal comparison can end the search immediately. Otherwise the answer selects a single physical run for the remaining probes. Both scan implementations matched Rust 1.88 on 9,948 histories, including 7,566 wrapped rings. The comparisons matched all 51,185 requested resident indices and returned orderings, including a stateful projection and 487 immediate matches at the wrap. A partition point requires a partitioned input for its mathematical result. The included Lean proofs cover the probe's physical bounds; the typed Reference replay separately covers 105 histories. [Rust replay](by.rs) · [Native conformance](by-check.py) · [Bounds proofs](By.lean) · [Reference replay](ByReference.lean)

The [query client](by_cost.vive) defines the word and owner workers. The driver resolves the worker from the generated interface and counts the query batch separately from construction and disposal. The [sorted insertion order](sorted.vive) is shared with the conformance clients.

Keeping a physical base for the selected run used 21–28% fewer search instructions than translating every probe from a logical position, across all 48 measured cells. For 4,096 binary searches over 65,536 wrapped words the counts were 2,525,374 for the logical scan, 1,817,744 for the selected scan, 722,026 for Rust and 2,220,408 for C++. On two-word heap owners the same four counts were 2,811,090, 2,184,358, 1,088,094 and 2,388,663. These counts exclude construction and destruction. The C++ control uses standard lower bound or partition point over its segmented deque and can visit a different sequence of residents. [All scan comparisons](results/by-scan-comparison.tsv) · [Whole and search-only counts](results/by-instructions.tsv) · [Measurement driver](by-cost.py)

The elapsed comparison used the same prepared rings, timed only the query batch, and linked each set of workers in two different layouts. In 84 cells it admitted 672 of 904 pairs, each with at least 98% CPU time and zero busy ticks on the sibling. Compared with the logical scan, the selected scan took 0.759–0.785 times as long on words and 0.800–0.924 times as long on heap owners. For 4,096 caller comparisons over 65,536 wrapped words it took 318 µs, versus 409 µs for the original scan, 150 µs for Rust and 661–665 µs for C++. Wrapped heap owners took 932–935 µs against 1,079–1,097 µs for the original scan. In separately paired runs against Rust, the same Vive owner workload took 931–950 µs and Rust took 691–692 µs. The `alternate` rows name the original logical scan; `checked_ns` and `other_ns` are batch medians, and the ratio column is the median of the individual paired ratios. [All elapsed cells](results/by-elapsed.tsv)

## Full lifecycles

Each timed child builds and drains the deque. The six lookup modes perform lower, upper and first-equal queries with ordered external keys, permuted external keys or resident keys. The two control modes only build and drain. The timed Rust control uses `VecDeque::partition_point` for both bounds and `get` at the lower bound for first-equal search. The conformance suite separately checks the answer against Rust’s `binary_search_by`, which can return any equal index. The heap element is a two-word allocation with pointer and length metadata in both rings (Rust `Box<[u64]>`). [Vive workload](workload.vive) · [Rust workload](clock.rs) · [Allocation histories](results/allocations.tsv)

The three implementations compared were logical-index search, separate checked run accesses, and direct checked accesses through a single storage view. The run-descriptor version accelerated three wrapped heap workloads but slowed all six large word search workloads in both layouts. The one-view version accelerated all 12 large search cases with no material loss on the build/drain controls. A material gain requires both layout medians at most 0.95 of the logical baseline and both upper quartiles below one. A material loss requires both medians at least 1.05 and both lower quartiles above one. The single-view cohort admitted 384 of 500 six-order groups with 1,152 measured children. Each admitted child had at least 98% CPU/wall and no sibling busy ticks. The current D38 builds of all three variants reproduce their original workload C, objects, linked products and allocation tables. [Logical baseline](results/logical-rust.tsv) · [Anchored run comparison](results/anchored-comparison.tsv) · [Selected comparison](results/selected-comparison.tsv) · [Source and compiler pins](results/source-pins.json)

At 65,536 elements these are Vive times divided by the stock Rust times, shown with the clock driver linked first and then the kernel linked first. Ratios above one mean Vive took longer.

| Lifecycle | Words | Heap owners |
| --- | ---: | ---: |
| Build and drain, contiguous | 1.061 / 1.016 | 0.983 / 1.000 |
| Build and drain, wrapped | 1.033 / 0.992 | 0.955 / 1.017 |
| Ordered external queries, contiguous | 1.345 / 1.351 | 1.146 / 1.152 |
| Ordered external queries, wrapped | 1.308 / 1.322 | 1.151 / 1.161 |
| Permuted external queries, contiguous | 1.427 / 1.430 | 1.225 / 1.240 |
| Permuted external queries, wrapped | 1.376 / 1.383 | 1.223 / 1.232 |
| Permuted resident keys, contiguous | 1.419 / 1.415 | 1.241 / 1.234 |
| Permuted resident keys, wrapped | 1.375 / 1.387 | 1.204 / 1.204 |

With permuted resident keys in a wrapped ring, the selected worker takes 0.737 / 0.740 times the original logical-index time for words and 0.717 / 0.704 times for heap owners. Rust remains faster in every large search workload. Those end-to-end times include key construction and teardown. [All 4K and 65K results](results/selected-comparison.tsv)

Build the repository's `core` targets `vive`, `nativeC` and `Vive.Core.Reference.Operations`. Run `lake env lean bench/deque-search/Search.lean`, `python3 bench/deque-search/check.py --sanitize` and `python3 bench/deque-search/runs.py --sanitize` from `core`.

For the historical timing comparison, use the [recorded compiler and source revisions](results/source-pins.json). Build the selected products with `python3 bench/deque-search/measure.py --out /tmp/search-selected`. In separate checkouts of the historical source apply each control patch, then run the same command with distinct output directories. Set `RUSTC` to Rust 1.88 and `CC` to Clang 18. Run `python3 bench/deque-search/compare.py --logical /tmp/search-logical --candidate /tmp/search-selected --variant hoisted --out /tmp/search-comparison --cpu <free-cpu>`. Use `--variant runs` with the anchored products for the second control. [Logical patch](controls/logical.patch) · [Anchored patch](controls/anchored.patch)

## Borrowed membership and projected keys

See [owned collections](../../std/owned-collections.md) for a runnable
settlement example and the callback premises of the Reference proof.

`deque_contains` searches the two physical runs by structural equality. `deque_binary_search_by_key` compares projected keys in the existing cursor’s probe order. A projection that produces a key with an explicit disposal duty uses `deque_binary_search_by_key_with_settlement`. Both ordinary exits preserve the caller’s policy, including its updates before a refusal.

On the M5 Max, the checked implementation at `68f429959` matched Rust 1.88 on 3,753 projected histories, 1,354 allocation-denial schedules, 1,083 membership inputs and 534 ordinary word-key searches. The instrumented C runner accounted for 237,501 boxed releases. The 199 Reference cases checked complete outputs and owner accounting. Native runs used optimized and sanitized builds. These are correctness results. The [source and replay files](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/stdlib-deque-projected-replay-20261106.tar.gz) restore with `python3 scripts/artifacts.py restore stdlib-deque-projected-replay --from release`.
