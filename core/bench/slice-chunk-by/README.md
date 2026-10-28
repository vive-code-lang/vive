# Adjacent groups and sorted predicates

`slice_chunk_by` compares adjacent residents through shared references. Both directions pass the left element first. A false answer closes the current group. The caller can keep the returned slice and earlier references while advancing the same cursor.

`check.py` compares the ordinal of each predicate call, the group bounds, the size hint and the sorted result with Rust 1.88. Its stateful predicate makes repeated or reordered calls observable. The sorted client reads only the first forward group. `held_check.py` keeps the first probe and group live, asks for the next group from the back, and finishes each original move-only resident. Its allocator records which original allocation was released on every refusal.

From `core/`, run these against the normal compiler build.

```sh
lake env python3 bench/slice-chunk-by/check.py --out /tmp/vive-chunk-events
lake env python3 bench/slice-chunk-by/held_check.py --out /tmp/vive-chunk-custody
```
