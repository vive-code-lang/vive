# Search and binary heap

[Release timings and allocation counts](RESULTS.md)

Run from `core/` after `lake build`. The focused suite checks sorted subspans against independent lower/upper bounds, verifies refusal of an invalid span, denies a real heap backing allocation, retries the same incoming item and tracks the addresses of both payloads through destruction.

```sh
CC=gcc python3 bench/algorithms/check.py --sanitize
CC=clang CXX=clang++ RUSTC=/usr/local/bin/rustc python3 bench/algorithms/measure.py --out /tmp/vive-algorithms --cpu 30
```

The performance runner builds three native implementations around the same C clock. Each case uses 24 blocks of eight complete invocations on one pinned CPU. All six language orders occur in each consecutive group of six blocks. The independent Python model checks each timed digest, and a separate glibc run counts physical allocations and frees.

**Search.** Each invocation allocates and fills a sorted array containing two copies of each even value. It performs one first-equal search per element and folds the index and found bit into the result. Half the queries hit. Mode 0 visits keys in ascending order and mode 1 permutes the keys with an affine map over the power-of-two timed sizes. Rust uses `partition_point` plus an equality check and C++ uses `std::lower_bound` plus the same check. Array setup, checked subspan creation in Vive, and cleanup are included.

**Heap.** Start with the default capacity (mode 0) or reserve space for the initial size (mode 1). Insert `n` tickets, pop half, refill to `n` with new tickets, then drain. Every ticket owns a two-word heap allocation. Priorities repeat, and lexicographic payload comparison orders distinct tickets with equal priorities. Every popped rank and both payload words enter the digest. Rust uses `BinaryHeap`; C++ uses a vector with `push_heap` and `pop_heap` so it can move the winning ticket out. The benchmark includes growth, comparisons, extraction, and destruction.
