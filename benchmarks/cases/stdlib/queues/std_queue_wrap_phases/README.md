# Wrapped word deque phases

From the repository root, run `./benchmarks/bench check wrap-words-phase-fill` to check this workload or `./benchmarks/bench run wrap-words-phase-fill` to time it. Additional catalog shapes are selectable by explicit name; use `./benchmarks/bench list '*'` to find them.

Use these four opt-in shapes to decide whether to work on insertion, steady-state rotation, full-ring growth or removal. Each call runs the same 256-word head-quarter history as [the complete lifecycle](../std_queue_wrap_words/case.toml). It checks the same final order digest. Only the selected interval contributes to the sample.

| Shape | Timed work |
| --- | --- |
| `fill` | Construct the queue with initial capacity 256 and push words 0 through 255. C++ constructs a standard deque, whose API has no capacity hint. |
| `rotate` | Pop the front word and push it at the back 64 times. The queue is full before each pair. |
| `grow` | Push word 256 into the full, rotated queue. Vive and Rust grow the ring. C++ performs the equivalent push with its segmented deque. |
| `drain` | Pop 257 words from alternating ends, compute the order digest and release the queue. |

In the rotation phase, popping from a full ring makes the old head the next vacant tail cell. Pushing the same word puts it back into that cell and restores the original length. This phase isolates the head update, payload move and occupancy bookkeeping from allocation and digest arithmetic. The fill phase includes both the initial allocation and the 256 insertions. The [earlier 65,536-word study](../../../../../core/bench/deque-gap/occupancy/README.md) varied occupancy reads, flag stores and storage layout in the complete lifecycle.

Run `./benchmarks/bench run 'wrap-words-phase-*' wrap-words-head-quarter`. Compare `ns_per_call` to see each phase's contribution in ns per lifecycle. The native report also gives time per insertion, rotation pair, full push or removal. Each clock brackets one phase of one queue, preserving the original allocation history and hot state. Short intervals include clock overhead, especially the single C++ push. The four intervals come from independent samples. Use the uninstrumented whole lifecycle to confirm an improvement.
