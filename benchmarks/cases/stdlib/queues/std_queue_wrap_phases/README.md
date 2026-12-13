# Wrapped word deque phases

Use these cases to locate the cost of a change to the word deque. Each call runs the same history as `wrap-words-head-quarter`. It fills a deque, rotates it by a quarter of its capacity, pushes once more and drains it. The phase cases start and stop the clock around one interval of that history, so each operation sees the state produced by its predecessors. [Whole case](../std_queue_wrap_words/case.toml) · [Shared history](../../../../../core/bench/deque-gap/wrap.vive)

From the repository root, select the four phases explicitly and include the complete lifecycle to measure the overall effect. [Suite setup](../../../../README.md)

```sh
./benchmarks/bench check 'wrap-words-phase-*' wrap-words-head-quarter
./benchmarks/bench run 'wrap-words-phase-*' wrap-words-head-quarter
```

| Case | Timed work | Units per call |
| --- | --- | --- |
| `wrap-words-phase-fill` | Construct the deque and push words 0 through 255. Vive and Rust request capacity 256. | 256 insertions |
| `wrap-words-phase-rotate` | Repeatedly pop the front word and push it at the back. Each pair restores the full length. | 64 pop/push pairs |
| `wrap-words-phase-grow` | Push word 256 into the full, rotated deque. Vive and Rust grow the ring. | 1 push |
| `wrap-words-phase-drain` | Pop from alternating ends, starting at the front. Fold each word into an order-sensitive digest and release the deque. | 257 removals |

Rotation exercises the head update and slot reuse. In a full ring the old head becomes the vacant tail slot after a pop. The extra push then exercises growth with live words on both sides of the wrap point. Rust uses `VecDeque`. The C++ control performs the same sequence with segmented `std::deque`, whose constructor takes no capacity hint. [Rust control](../../../../../core/bench/deque-gap/controls.rs) · [C++ control](../../../../../core/bench/deque-gap/controls.cpp)

## Read the phase timings

The harness checks the same final digest for every phase before timing. In `results.json`, `ns_per_call` gives nanoseconds for the selected interval of one lifecycle. `ns_per_unit` divides by the count in the table. The phase samples are independent and each interval includes clock overhead, which matters most for the single push. Use the uninstrumented `wrap-words-head-quarter` result for the total. [Clock instantiation](phase.vive) · [Phase boundaries](clock.c) · [Digest check](workload.cpp) · [Units](case.toml)

An earlier 65,536-word experiment varied occupancy reads, flag stores and storage layout across the complete lifecycle. [Occupancy study](../../../../../core/bench/deque-gap/occupancy/README.md)
