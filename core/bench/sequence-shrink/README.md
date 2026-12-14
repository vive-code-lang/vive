# Shrinking sequence storage

Vectors, binary heaps and deques expose `shrink_to(minimum)` and `shrink_to_fit()`. The vector reserves a smaller replacement before opening a cursor on its elements. The heap uses the same transfer on its backing vector. Its elements keep their positions, so the heap does no additional comparisons. The deque takes the larger of the live length and the requested floor. If it exceeds half the current capacity, the deque keeps its backing, even after an exact reservation. Otherwise it rounds a positive target up to a power of two and transfers the residents in logical order across any wrap. A zero target releases all capacity. [Vector](../../std/vector_storage.vive) · [Heap](../../std/heap_storage.vive) · [Deque](../../std/deque_shrink.vive)

A refused replacement allocation returns the original container with its capacity, order and owners intact. The methods accept elements that need explicit settlement. The checker rejects a shrink call while a shared root remains live. Rust uses its own allocator and may keep spare space after a shrink request. The tests compare the public lower-bound guarantee against Rust and check Vive's exact physical capacity separately. [Typed lifetime](trace.vive) · [Observer](check.py) · [Rust oracle](stock.rs)

Each of GCC 13 and Clang 18 produced the following original counts at `a903914e`. The two compiler runs used ASan and UBSan on the exported C. The native observer followed each original payload through shrink, refusal and drain.

| Family | Rust cases | Native histories | Reference histories | Original payload releases | Resize refusal observations |
| --- | ---: | ---: | ---: | ---: | ---: |
| Vector | 98 | 260 | 7 | 778 | 4 |
| Binary heap | 98 | 260 | 7 | 778 | 4 |
| Deque | 208 | 522 | 23 | 2,110 | 6 |

The benchmark uses both eight-byte words and separately allocated two-word payloads. Each complete lifetime reserves capacity, inserts values, shrinks, observes capacity and consumes the resulting order. The five cases cover a no-op floor, half-full and sparse shrink-to-fit, a three-quarter floor, and an empty shrink-to-fit. The original driver passed 720 checked native/stock lifetimes, 120 Reference executions and 120 allocation histories. [Lifetime driver](measure.py) · [Typed workload](trace.vive) · [Rust workloads](clock.rs)

From `core/`, follow the [collection setup](../collections/README.md#check-the-operation) and run `python3 bench/sequence-shrink/check.py --sanitize`. The driver replays all 1,042 native histories through Reference, including the refused allocations. For each family the same typed client reports either a digest of the drained values or the final capacity. Both operations also accept mandatory elements and reject a live shared loan. Run `python3 bench/sequence-shrink/measure.py --out NEW_PRODUCTS` to build and exercise the measurement binaries.

## Performance

The benchmark measures complete lifetimes at `f96a3ee3`. Every trial reserves the requested capacity, inserts the chosen residents, issues one shrink, observes capacity, consumes survivors in the required order and destroys the backing. Owner payloads are separate two-word allocations. Rust uses its standard Vec, VecDeque or BinaryHeap. Each process uses its own calibrated repeat count. [Original Vive workload](https://github.com/vive-code-lang/vive/blob/f96a3ee3de21ca4dc23d64ddcf997fbe7c9667c3/core/bench/sequence-shrink/lifecycle.vive.in) · [Rust workload](clock.rs) · [Allocation ledger](results/allocations.tsv)

At a starting capacity of 65,536 and half occupancy, the median paired Vive/Rust ratios across the two link layouts were:

| Collection | Words | Owners |
| --- | ---: | ---: |
| Vec | 0.494 / 0.494 | 0.831 / 0.829 |
| VecDeque | 0.766 / 0.722 | 0.887 / 0.846 |
| BinaryHeap | 1.016 / 1.093 | 1.328 / 1.265 |

The word Vec took 63.01 and 62.98 µs versus Rust's 127.70 and 127.51 µs. The owning BinaryHeap took 4.61 and 4.66 ms versus 3.47 and 3.68 ms. Empty reserved deques took 1.407–1.415 µs versus 30–32 ns over both payload types and link orders. For an empty word Vec, the corresponding times were 31 ns versus 29 ns. The clock includes construction, growth or shrink, and final destruction, so it cannot attribute the deque difference to one operation. [All 120 rows](results/shrink-ratios.tsv)

The cohort admitted 960 of 1,216 pairs across all 120 cases. Its 2,912 processes include calibration and rejected pairs. The 24 timed executables match the native/stock controls from the measured receiver. Run `python3 bench/sequence-shrink/replay.py` from `core/` to reconstruct the 240 calibrations, all admission decisions and each paired ratio from the original samples. [Protocol](results/shrink-protocol.json) · [Samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/sequence-shrink/results/shrink-samples.jsonl.gz) · [Admissions](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/sequence-shrink/results/shrink-groups.jsonl.gz) · [Qualification](results/qualification.json)

The `a3ed202c` receiver on the public sparse-destructor guard passed the Rust, Reference, ownership and allocation-refusal checks on both C compilers. Ten of its 12 Vive timed executables matched the measured `f96a3ee3` products. Both owning deque executables changed. Each of the 12 stock executables matched after rebuilding Rust with the original source-path prefix. The table above retains the original timing cohort. [Receiver products](results/receiver-8ea.json)
