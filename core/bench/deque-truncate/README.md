# VecDeque truncate and clear

`deque_truncate` disposes of each removed element in forward logical order. An index at or beyond the length leaves the deque unchanged. `deque_clear` disposes of every element, resets the head to zero and retains the allocation for refill. The retained prefix stays in place. Both operations require an element type that permits implicit disposal. [Library](../../std/owned_deque.vive) · [Rust method mapping](results/rust-methods.tsv)

The [suffix client](suffix.vive) releases survivors after both successful and refused insertions. The [timed workload](workload.vive) records the retained length before refilling and uses the [same fill and pop operations](../deque-transfer/data.vive) as the transfer benchmark.

The conformance suite compared 900 stock Rust destructor sequences per host, including suffixes across the physical wrap. GCC 13 and Clang 18 sanitizer runs each checked 15,300 native allocation and settlement histories and 81 Reference executions. Each host checked 148,428 original payload pointers and 1,350 clear/refill cases that started at physical slot zero. The checker refused truncation with a live resident loan and implicit disposal of an element with a pending obligation. [Conformance suite](check.py) · [Allocator observer](audit.c)

The Lean model composes the actual checked Reference take and drop operations. For a sequence of distinct, occupied original positions it gives the remaining length, unchanged backing capacity, empty removed cells, unchanged other cells, and the memory obtained by releasing the original values in order. The ring lemmas relate the increment-and-mask traversal to logical suffix indices. The proof assumes the ring invariant. Native compiler and allocator refinement remain open. [Reference proof](Suffix.lean)

## Full lifecycles

Each sample constructs and drains a public deque. The primary Rust heap element is `Box<[u64]>` of length two. It and Vive's owner both occupy 16 bytes in the deque, aligned to eight bytes on the measured host. A separate Rust `Box<[u64; 2]>` control occupies eight bytes and owns the same 16-byte allocation. The three implementations ran in every order at 4,096 and 65,536 elements, with both executable link layouts. The cohort admitted 384 of 471 groups and 1,152 measured children. Every admitted child received at least 98% CPU/wall and had zero sibling busy ticks. [All pairwise ratios](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/deque-truncate/results/paired-layouts.tsv) · [Allocation counts](results/allocations.tsv) · [Source pins and cohort metadata](results/source-pins.json)

At 65,536 elements the cells below give Vive time divided by the matched Rust time, with the clock driver linked first and then the kernel linked first. Ratios above one mean Vive took longer.

| Lifecycle | Words | Heap owners |
| --- | ---: | ---: |
| Build and pop, contiguous | 1.102 / 1.113 | 0.954 / 0.999 |
| Build and pop, wrapped | 0.982 / 1.070 | 0.946 / 0.999 |
| Truncate at half, contiguous | 1.377 / 1.415 | 0.947 / 0.989 |
| Truncate at half, wrapped | 1.244 / 1.349 | 0.944 / 0.998 |
| Clear, wrapped | 1.697 / 1.892 | 0.937 / 0.993 |
| Truncate at half and refill, wrapped | 1.118 / 1.163 | 0.946 / 0.992 |
| Clear and refill, wrapped | 1.175 / 1.230 | 0.953 / 0.994 |
| Truncate at the current length, wrapped | 0.978 / 1.068 | 0.939 / 1.003 |

Wrapped half truncation took 1.24–1.35 times Rust's time for words and 0.94–1.00 times for matched heap owners. Clear retained the allocation in both implementations. Its word lifecycle took 1.70–1.89 times Rust's time; clear followed by refill took 1.17–1.23 times. The earlier two-arm study used the fixed-array Rust element. It measured a different resident layout and is reported separately. [Earlier fixed-array results](results/fixed-array-4134.tsv)

From the repository's `core` directory, build `vive`, `nativeC` and `Vive.Core.Reference.Operations`. Run `lake env lean bench/deque-truncate/Suffix.lean` and `python3 bench/deque-truncate/check.py --sanitize` for the proof and conformance suite. Set `RUSTC` to Rust 1.88 and `CC` to Clang 18. `python3 bench/deque-truncate/measure.py --out /tmp/suffix-current` builds the primary products and compares their answers and allocation counts. In a separate checkout apply the fixed-owner patch and run the same command with `--out /tmp/suffix-fixed`. Then run `python3 bench/deque-truncate/compare_layouts.py --current /tmp/suffix-current --fixed /tmp/suffix-fixed --out /tmp/suffix-clock --cpu <free-cpu>`. [Fixed-array source patch](controls/fixed-owner.patch) · [Three-arm runner](compare_layouts.py)
