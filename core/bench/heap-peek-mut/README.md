# Editable binary heap roots

A nonempty heap moves into a `HeapPeekMut<T>` guard. A shared read through the guard returns the actual maximum and prevents moving the guard while that reference is live. An unchanged guard can return the heap directly. Popping the guard returns the same element as an ordinary maximum pop.

For mutation, opening the guard moves the root to its caller and leaves a `HeapRootEdit<T>` ticket owning the original allocation. Closing the ticket installs the caller's value and repairs the heap. Removing the selected value instead fills its vacancy with the old last element and repairs the heap. Both tickets require explicit completion even for word elements. No edit step allocates. The two-state API lets a client observe and then decide whether to change the priority.

The checked suite compares the [editable root client](jobs.vive) against Rust's `BinaryHeap::peek_mut` and an independent model. It covers empty and singleton heaps, genuine owned payloads, decreasing and increasing priorities, tied priorities, alternating edits/removals and direct guard pops. The allocator records each physical payload release and refuses every construction allocation in turn. Five rejected clients exercise live loans and mandatory tickets. The four Lean lemmas show how the existing compaction model preserves all other pre-sift residents. Heap order is also checked by draining against Rust. [Suite](check.py) · [Cursor lemmas](Root.lean) · [Matched native workload](measure.py)

On a Xeon 8573C, Clang 18.1.3 and Rust 1.88 used a common monotonic C driver with O3, x86-64-v3 and no LTO. The measured source was `13859685`. Each lifecycle reserves and builds a max heap of tagged owned elements, performs the requested inspections or edits, then drains and releases the heap. Denying construction allocations is a separate functional test. A separate instrumented release run confirms exactly one 16-byte payload allocation per job and one heap allocation in both implementations, with all freed and no resizes.

At 65,536 elements, median paired Vive/Rust time ratios were 1.399 for unchanged guard reads, 1.398 for lowering priorities, 1.394 for raising them, 1.408 for alternating edits and removals, 1.415 for direct guard pops and 1.419 for build/drain alone. Each of 12 size/workload cells has eight matched pairs, four in each arm order. 96 of 167 attempted pairs met the zero-sibling-busy-ticks and 98% CPU/wall condition. The ratios measure complete lifecycles. [Times and paired quartiles](results/complete-lifecycles.tsv)

## Replaying the ownership checks

From `core/`, follow the [collection setup](../collections/README.md#check-the-operation). Run `python3 bench/heap-peek-mut/check.py --sanitize` to compare the complete edit histories and inspect the rejected clients. The probes keep the item or heap loan live until after the attempted edit.

At Core `6110b259`, the earlier `drop_view` probe left the borrowed item unused. The checker reported an unsettled `HeapRootEdit<word>` at the fault, so the live-loan assertion failed.
