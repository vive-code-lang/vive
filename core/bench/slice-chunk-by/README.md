# Adjacent groups and sorted predicates

`slice_chunk_by` compares adjacent residents through shared references. Call `slice_chunk_by(data)?` to open the cursor. The steps, probe and finish also read `data`. Both directions pass the left element first. A false answer closes the current group. The caller can keep the returned slice and earlier references while advancing the same cursor. `slice_chunk_by_size_hint(data, groups)?` reads both inputs.

`check.py` compares the ordinal of each predicate call, the group bounds, the size hint and the sorted result with Rust 1.88. Its stateful predicate makes repeated or reordered calls observable. The sorted client reads only the first forward group. The [held client](held.vive) keeps the first probe and group live, asks for the next group from the back, and finishes each original move-only resident. `held_check.py` tests that client and records which original allocation was released on every refusal. The split and grouping clients share the code to [allocate and settle three residents](../slice-split/held_input.vive).

From `core/`, run these against the normal compiler build.

```sh
lake env python3 bench/slice-chunk-by/check.py --out /tmp/vive-chunk-events
lake env python3 bench/slice-chunk-by/held_check.py --out /tmp/vive-chunk-custody
```

## Mutable groups

`slice_chunk_by_mut` owns a buffer and its predicate. Each call to `slice_chunk_by_mut_next` or `slice_chunk_by_mut_next_back` lends the visitor one nonempty group. The predicate receives shared references to adjacent residents in their original left-to-right order. A predicate refusal leaves the unread interval available for retry. A visitor refusal consumes its group and preserves any edits it already made. `slice_chunk_by_mut_size_hint(iter)?` reads the remaining bounds. Closing the cursor returns the buffer and the predicate. [Checked implementation](../../std/slice_chunk_by_mut.vive)

`slice_chunk_by_mut_visit` and `slice_chunk_by_mut_visit_back` traverse an existing mutable child without taking ownership of the parent. Both release the shared view before lending the group for editing. The parent retains elements outside the selected child. Rust's iterator also permits keeping one returned mutable slice while asking for another. Vive's visitor keeps each borrow inside its call. [Interior child fixture](../slice-split/mutable/cursors.vive) · [Range partition proof](../slice-split/mutable/Bounds.lean)

On compiler `8cb65a78`, source `a08c167a` matched Rust 1.88 on 1,024 cursor histories and 540 borrowed-child histories. The comparison retains every predicate pair, visit, edited word, cursor size hint, and status. A second receiver followed original allocation identities and release order in 130 owning-cursor and 260 borrowed-child histories. These included 63 physical setup refusals across the two owning cohorts. [Word and Rust histories](../slice-split/mutable/check.py) · [Original-owner histories](../slice-split/mutable/check_owners.py)

The table reports Callgrind guest instructions on 65,536 words. The measured region includes constructing the cursor or obtaining the mutable child, comparing neighbors, reversing each group, and finishing the traversal. Input construction and final validation are outside the interval. Scanning the already-borrowed child directly reduced the forward singleton case from 4,390,964 instructions to 2,490,391. [Reproduce the 40 comparisons](../slice-split/mutable/profile.py)

| Operation | Vive | Rust |
| --- | ---: | ---: |
| Owning cursor, all words in one group | 712,778 | 835,636 |
| Borrowed child, singleton groups forward | 2,490,391 | 1,638,418 |
| Borrowed child, singleton groups backward | 2,818,069 | 1,638,423 |
| Borrowed child, groups of eight forward | 1,597,466 | 1,261,601 |
| Borrowed child, groups of eight backward | 1,581,085 | 1,245,221 |
