# Search, binary heap and stable sorting

Use these fixtures when changing comparison order or owner movement. The first runner checks sorted subspans against independent lower and upper bounds. It also refuses an invalid span, denies a heap allocation, retries the same item and tracks payload addresses through destruction. The indexed runner checks where each owner moves. The stable-sort runner checks the order of equal keys.

For a `Vector<KeyValue<K,V>>`, the [key sorter](../../std/stable_sort.vive) offers two readers. `vector_key_run_direction(rows)?` returns 0 for nondecreasing keys, 1 for strictly decreasing keys and 2 otherwise. `using p := vector_key_permutation(rows)?` gives each sorted position its original row index. Neither reader moves a resident. End any live row loans before passing the whole vector. To reorder the rows in place, call `vector_stable_sort_by_key(edit rows)?`. Both the permutation and the in-place sort preserve the input order of equal keys.

## Run the correctness checks

From `core/` with the [Core tools](../README.md) built and GCC with ASan/UBSan installed, run

```sh
CC=gcc python3 bench/algorithms/check.py --sanitize
CC=gcc python3 bench/algorithms/check_indexed.py --sanitize
CC=gcc python3 bench/algorithms/check_stable.py --sanitize
```

Run `python3 bench/algorithms/check_ascii.py` to check decimal overflow policies and signed and unsigned radix readers through the native API. [Native parser check](check_ascii.py)

## Compare complete operations

The [runner](measure.py) can validate the workload before you time it. From `core/` on Linux with glibc, Clang, clang++ and Rust, run

```sh
out=$(mktemp -d)
CC=clang CXX=clang++ RUSTC=rustc python3 bench/algorithms/measure.py --out "$out"
```

Success reports agreement for the reference, three native implementations and the separate allocation audits. To collect timings, add `--cpu` followed by a logical CPU available on your host and choose a fresh output directory. The recorded comparison is in [release timings and allocation counts](RESULTS.md).

The performance runner builds three native implementations around the same C clock. Each case uses 24 blocks of eight complete invocations on one pinned CPU. All six language orders occur in each consecutive group of six blocks. The independent Python model checks each timed digest, and a separate glibc run counts physical allocations and frees.

The indexed suite moves a non-disposable resource through exchanges, swaps, reversals and rotations. It compares 648 native traces with an independent list model, recording the payload addresses and exact values freed on each trace. It also injects all seven possible allocation refusals and exercises a word used as both the exchange index and the incoming value. The reference interpreter uses the [ownership model](../../Vive/Core/IndexedBuffer.lean) directly.

**Search.** Each invocation allocates and fills a sorted array containing two copies of each even value. It performs one first-equal search per element and folds the index and found bit into the result. Half the queries hit. Mode 0 visits keys in ascending order and mode 1 permutes the keys with an affine map over the power-of-two timed sizes. Rust uses `partition_point` plus an equality check and C++ uses `std::lower_bound` plus the same check. Array setup, checked subspan creation in Vive, and cleanup are included.

The checked `select.lt dst a b yes no` chooses a word without branching in the source. `select.eq` and `select.le` use the same operand order. All inputs must be live before the instruction, so `dst` may also be an input. The native renderer gives Clang an unpredictability hint. `search_bound` uses select to advance its base by half the remaining size or keep it in place.

**Heap.** Start with the default capacity (mode 0) or reserve space for the initial size (mode 1). Insert `n` tickets, pop half, refill to `n` with new tickets, then drain. Every ticket owns a two-word heap allocation. Priorities repeat, and lexicographic payload comparison orders distinct tickets with equal priorities. Every popped rank and both payload words enter the digest. Rust uses `BinaryHeap`; C++ uses a vector with `push_heap` and `pop_heap` so it can move the winning ticket out. The benchmark includes growth, comparisons, extraction, and destruction.

**Heap conversion.** `heap_from_vector` heapifies the initialized vector in place from its last parent to its root. `heap_into_vector` gives the caller the same storage in heap order. `heap_into_sorted_vector` repeatedly moves the maximum to the end of the same allocation, producing ascending order. `vector_heap_sort_range` sorts a half-open subrange and returns an error with the original sequence on invalid bounds. The conformance suite checks parent/child order, original owner addresses, borrowed comparisons and unchanged elements on both sides of each sorted subrange. [Heap and sort conformance](../order-statistics/check.py)

**Stable sort.** Reserve `n` entries, give each an independent two-word payload and sort by its rank. Mode 0 mixes 64 repeated ranks. Mode 1 supplies sorted runs with eight equal ranks. The digest observes both payload words in reverse traversal order, so reordering ties changes the result. Rust uses `Vec::sort_by_key` and C++ uses `std::stable_sort`. The focused suite also checks descending and all-equal input, tracks physical payload addresses and release order, and denies every allocation in a 17-entry mixed trace.
