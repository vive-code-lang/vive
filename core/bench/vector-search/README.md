# Structural searches on borrowed vectors

Import `std/vector_search.vive`. The vector and query are read references. All three functions accept a half-open range in a sorted vector and return an absolute index. `vector_lower_bound` finds the first key greater than or equal to the query. `vector_upper_bound` finds the first strictly greater key. `vector_binary_search` returns the lower bound and a word indicating whether the key was found in the range.

An empty valid range returns its start. A miss returns an insertion position up to the range end. Invalid bounds return an error with the result vacant. Structural comparison follows the key type, so a composite key can own its data and the query may borrow a resident of the same vector. Search takes logarithmic comparisons and allocates no storage.

The custody test checks original addresses and contents of independent owning queries and residents, sorted composite records with duplicate ranks, every subrange edge in its cases, and allocator refusal during construction. Python bisection supplies the expected positions, and the reference evaluator checks a sample of the same histories. [Library](../../std/vector_search.vive) · [Checked client](probe.vive)

```sh
CC=clang python3 bench/vector-search/check.py
CC=gcc python3 bench/vector-search/check.py --sanitize
```
