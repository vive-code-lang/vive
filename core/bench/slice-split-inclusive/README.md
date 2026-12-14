# Inclusive slice splitting

`slice_split_inclusive` returns shared chunks of the original slice. Each separator belongs to the chunk on its left. Forward traversal tests the last remaining element. Reverse traversal skips that element when looking for the previous boundary. An empty slice yields no chunk. Open the cursor with `slice_split_inclusive(data)?`. The steps, probe and finish all read `data`. Call `slice_split_inclusive_size_hint(data, it)?` to read both arguments without advancing.

The stock receiver calls Rust 1.88 `split_inclusive` with stateful predicates and mixed `next` and `next_back` schedules. The [Vive client](trace.vive) reads each size hint and keeps the separator in the returned chunk. The native receiver checks predicate order, chunk bounds, original resident addresses and payload release. Its allocation refusals exercise the same mandatory residents as the other shared splitters.

From `core/`, run the comparison with the normal compiler build.

```sh
lake env python3 bench/slice-split-inclusive/check.py
```
