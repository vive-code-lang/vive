# Partial vector compaction

Each workload fills a reserved vector with consecutive words or independently allocated two-word owners. It removes the first zero, one-quarter, one-half, or all of the elements. It finishes the cursor, pops the survivors from the back, folds their values into an order-sensitive digest, and frees the buffer. Rust uses `Vec::drain` and C++ uses `vector::erase` over the same prefix. Empty and fully removed prefixes distinguish the constant-time close cases from finishes that must move a suffix.

The [shared scan](workload.vive) edits `vec` in place. It moves the buffer into a cursor and drops each removed item. `vec = compact_finish(move cur)?` restores the buffer and leaves the unread suffix in order. The [word](finish_words.vive) and [owner](finish_owners.vive) callers use `while try buffer.take` to drain it. Each owner stays live for both reads and is released by `using data` at the end of the visit.

The previous Vive arm reads the original clients from Git revision `64a3b7d` and compiles them against the old `compact.finish` instruction, exposed through a one-instruction wrapper. The suite also compares the existing adjacent-deduplication clients against their previous versions. Those clients normally finish with no unread elements.

From a built Core checkout, supply the parent checkout containing the old instruction and its built compiler.

```sh
python3 bench/compact-finish/measure.py --out /tmp/compact-finish \
  --previous-core /path/to/previous/core --previous-revision <parent-commit> \
  --source-revision <client-commit> --cpu <reserved-cpu>
```

The driver checks small inputs with the interpreter, every size against an independent digest, and allocation/free counts in separate native executions. The timing matrix uses 4,096 and 65,536 elements and all 24 execution orders across the four implementations.

[First checked loop timings](RESULTS.md) · [Carry-to-exhaustion timings](carry/README.md)
