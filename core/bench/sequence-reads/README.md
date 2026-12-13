# Borrowed deque and list reads

The [deque](deque_reads.vive) and [list](list_reads.vive) clients build a collection of distinct two-word owners, rotate one quarter of the values from front to back, observe both ends and traverse all elements. Modes 0 and 1 index a deque in ascending or permuted order. The list uses a checked cursor in forward or reverse order. Rust uses `VecDeque::get` and `LinkedList` iterators. C++ uses indexed `std::deque` and bidirectional `std::list` iteration.

The Vive collections reserve `n` slots, as does the Rust deque. Rust's list and the C++ containers manage their own internal allocations. All arms allocate and free exactly `n` two-word payloads. The Python oracle computes the rotated sequence independently. The native clock covers the full lifecycle, including growth or reservation, rotation, reading and destruction.

From `core/`, use an available physical core for the 24 balanced blocks, four complete lifecycles per sample.

```sh
CC=clang CXX=clang++ RUSTC=rustc python3 bench/sequence-reads/measure.py \
  --out /tmp/vive-sequence-reads --source-revision "$(git rev-parse HEAD)" --cpu 30
```
