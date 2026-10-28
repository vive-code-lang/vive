# Shrinking sequence storage

Vectors, binary heaps and deques expose `shrink_to(minimum)` and `shrink_to_fit()`. The vector reserves a smaller replacement before opening a cursor on its elements. The heap uses the same transfer on its backing vector. Its elements keep their positions, so the heap does no additional comparisons. The deque reserves a power-of-two ring and appends its original sequence in logical order, including when the source crosses the end of its backing. A floor within the upper half of the current ring cannot produce a smaller ring. [Vector](../../std/vector_transfer.vive) · [Heap](../../std/binary_heap.vive) · [Deque](../../std/deque_shrink.vive)

A refused replacement allocation returns the original container with its capacity, order and owners intact. The methods accept elements that need explicit settlement. The checker rejects a shrink call while a shared root remains live. Rust uses its own allocator and may keep spare space after a shrink request. The tests compare the public lower-bound guarantee against Rust and check Vive's exact physical capacity separately. [Checked client and observer](check.py) · [Rust oracle](stock.rs)

Each of GCC 13 and Clang 18 produced the following original counts at `a903914e`. The two compiler runs used ASan and UBSan on the exported C. The native observer followed each original payload through shrink, refusal and drain. The same source writer includes six clients accepted with mandatory elements and six rejected live-loan clients.

| Family | Rust cases | Native histories | Reference histories | Original payload releases | Resize refusal observations |
| --- | ---: | ---: | ---: | ---: | ---: |
| Vector | 98 | 260 | 7 | 778 | 4 |
| Binary heap | 98 | 260 | 7 | 778 | 4 |
| Deque | 208 | 522 | 23 | 2,110 | 6 |

The benchmark uses both eight-byte words and separately allocated two-word payloads. Each complete lifetime reserves capacity, inserts values, shrinks, observes capacity and consumes the resulting order. The five cases cover a no-op floor, half-full and sparse shrink-to-fit, a three-quarter floor, and an empty shrink-to-fit. The original driver passed 720 checked native/stock lifetimes, 120 Reference executions and 120 allocation histories. [Lifetime driver](measure.py) · [Checked workload](lifecycle.vive.in) · [Rust workloads](clock.rs)

From `core/`, run `python3 bench/sequence-shrink/check.py --sanitize` for stock, custody and allocation-refusal cases. Run `python3 bench/sequence-shrink/measure.py --out NEW_PRODUCTS` to build and exercise the measurement binaries.
