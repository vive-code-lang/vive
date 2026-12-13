# BinaryHeap drain

The [resource example](held.vive) removes a `Duty` from either end and exhausts the cursor. Its [caller](../heap-storage/held.vive) keeps that item live while the recovered heap takes and returns a second one.

[Opening a drain](probe.vive) moves the heap into a private cursor. Each call to `heap_drain_next` or `heap_drain_next_back` hands the caller an original element in heap storage order. The cursor can return its remaining length without moving anything. Closing it gives the caller the empty heap with its original allocation and capacity. When elements have no implicit disposer, callers take and settle them individually. Finishing with live elements returns the drain intact. [Library](../../std/binary_heap.vive) · [Mandatory-resource client](held.vive)

Both GCC 13 and Clang 18 sanitizer builds checked 300 stock Rust traces, 4,740 native allocation histories, 74 Reference executions and five rejected clients each. The native traces checked 1,500 retained backing addresses and 11,220 reads from original payload addresses. A second client covered mandatory resources with 18 Rust traces and 90 native and Reference histories per host. The Lean proof covers the full compaction cursor, taking either end and recovering the exhausted buffer. [Rust oracle](stock.rs) · [Ownership checks](check.py) · [Proof](Drain.lean)

## Rust 1.88 timings

The [benchmark](workload.vive) builds a heap, applies one of the operations below and destroys all remaining elements. Both implementations use the same decreasing input order and consume the returned values. Words occupy eight bytes. The owning variant gives each element a separate two-word allocation. Each entry is the median Vive time divided by Rust time at 65,536 elements, with the clock linked first and then the kernel linked first.

| Lifecycle | Words | Owners |
| --- | ---: | ---: |
| Build and drop | 1.441 / 1.270 | 0.686 / 0.689 |
| Drain from the front | 1.252 / 1.134 | 1.001 / 0.994 |
| Drain from the back | 1.240 / 1.131 | 0.979 / 0.979 |
| Alternate ends | 1.255 / 1.098 | 0.958 / 0.964 |
| Close immediately | 1.452 / 1.263 | 0.980 / 0.973 |
| Take up to 16, then close | 1.450 / 1.161 | 0.964 / 0.959 |
| Take half from alternating ends, then close | 1.328 / 1.177 | 0.958 / 0.958 |
| Drain, refill half, then drop | 1.165 / 1.179 | 0.956 / 0.954 |

The build-and-drop control already costs more than Rust for words and less for owners. These figures measure the whole lifecycle. They do not separate time spent draining from setup or destruction. The 64 cells cover 4,096 and 65,536 elements, two payloads and both link orders. Of 568 attempted pairs, 512 met the CPU-time and sibling-isolation criteria. All accepted children spent at least 98.43% of wall time on CPU. [Paired medians and quartiles](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/heap-drain/results/paired-rust.tsv) · [Allocations and digests](results/allocations.tsv) · [Measured source](results/sources.json)

From `core/`, follow the [collection setup](../collections/README.md#check-the-operation). Run `python3 bench/heap-drain/check.py --sanitize` for the custody checks or `python3 bench/heap-drain/measure.py --out /tmp/vive-heap-drain` for the untimed Rust and allocation controls.
