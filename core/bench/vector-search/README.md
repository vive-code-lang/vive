# Structural searches on borrowed vectors

[Release timings and allocation audits](RESULTS.md)

Import `std/vector_search.vive`. The vector and query are read references. All three functions accept a half-open range in a sorted vector and return an absolute index. `vector_lower_bound` finds the first key greater than or equal to the query. `vector_upper_bound` finds the first strictly greater key. `vector_binary_search` returns the lower bound and a word indicating whether the key was found in the range.

An empty valid range returns its start. A miss returns an insertion position up to the range end. Invalid bounds return an error with the result vacant. Structural comparison follows the key type, so a composite key can own its data and the query may borrow a resident of the same vector. Search takes logarithmic comparisons and allocates no storage.

The custody test checks original addresses and contents of independent owning queries and residents, sorted composite records with duplicate ranks, every subrange edge in its cases, and allocator refusal during construction. Python bisection supplies the expected positions, and Reference checks every outcome with the same allocation refusals. [Library](../../std/vector_search.vive) · [Checked client](probe.vive)

```sh
CC=clang python3 bench/vector-search/check.py
CC=gcc python3 bench/vector-search/check.py --sanitize
```

## Native workloads

Each implementation builds a sorted vector with three copies of each even rank and a separate vector of queries alternating equal keys and odd misses. The owning version allocates a distinct two-word key in both vectors, including duplicates. Each probe borrows a query and cycles through lower bound, upper bound and first-equal binary search. The four modes use ascending or permuted query order over a whole vector or a window of up to 65 keys. Each result enters an order-sensitive digest before both vectors are destroyed.

Rust uses slice `partition_point` and checks the first candidate for binary search. C++ uses `std::lower_bound` and `std::upper_bound`. Python bisection independently computes every expected digest. The allocation audit checks both backings and two independently owned keys per input rank in the owning representation.

```sh
CC=clang CXX=clang++ RUSTC=rustc python3 bench/vector-search/measure.py \
  --out /tmp/vive-vector-search --source-revision "$(git rev-parse HEAD)" --cpu 30
```
