# Bulk heap lifecycles

[Release timings and allocation audits](RESULTS.md)

The [build workload](workload.vive) fills a reserved vector, adopts it into a max-heap, pops up to 16 largest keys, and drops the rest. The sorted workload builds the same heap, consumes it into its existing vector in ascending order, then drains that vector from its end. Each popped key contributes to the digest. The owning variant reads both words from every observed key. The four input orders are mixed unique, ascending, descending and repeated ranks.

Rust uses `BinaryHeap::from`, `pop` and `into_sorted_vec`. C++ uses `std::make_heap`, `std::pop_heap` and `std::sort_heap` on a vector. Every implementation reserves the vector up front and creates one separate two-word allocation per owning key. Timings include construction, observation and destruction. The Python oracle uses the sorted multiset of ranks, and small cases also run through the Vive interpreter. Each size, type and order has a separate allocation audit and 24 balanced timing blocks of four lifecycles.

Run from `core/` with a free physical core for timing. Omit `--cpu` to run the digest and allocation checks alone.

```sh
CC=clang CXX=clang++ RUSTC=rustc python3 bench/heap-bulk/measure.py \
  --out /tmp/vive-heap-bulk --source-revision "$(git rev-parse HEAD)" --cpu 30
```
