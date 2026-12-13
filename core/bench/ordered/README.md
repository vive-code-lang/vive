# Ordered collection checks

[Release timings and allocation counts](RESULTS.md)

Run from `core/` after building the Core tools.

```sh
CC=clang python3 bench/ordered/check.py
CC=gcc python3 bench/ordered/check.py --sanitize
CC=gcc python3 bench/ordered/check.py --entry --sanitize
CC=clang python3 bench/ordered/check_traversal.py
CC=gcc python3 bench/ordered/check_traversal.py --sanitize
CC=clang python3 bench/ordered/check_custody.py
CC=gcc python3 bench/ordered/check_custody.py --sanitize
CC=gcc python3 bench/ordered/check_lookup.py --sanitize
```

The shape suite uses 190 snapshots with 48,749 insertion, deletion and lookup results. Python independently maintains the expected bindings. After each history it traverses the encoded tree, inspects the key intervals and occupancy of every node, checks uniform leaf depth, and partitions all allocated node and entry indices between the live tree and its free lists. One pass uses direct insertion and word lookup. A second pass uses occupied/vacant entry tickets and shared generic lookup, so both search paths see the same splits, merges and reused cells. The histories include four-level trees, root splits and contractions, missing-key deletions and repeated reuse. One history retires an internal node, reuses it as a leaf and looks up an absent key whose former child link would lead into a cycle.

The traversal suite checks the [public client](traversal.vive) on 6,024 forward and reverse cursors against Python's sorted order and bisection, including empty bounds, early stop, key comparison and retained edits to visited values. It also checks 27 ordered-set histories with forward and reverse bound scans, borrowed keys and alternating extreme pops and 1,000 overlapping or invalid word copies. Small public-client cases run through the reference evaluator.

The [custody client](custody.vive) uses an owned key and a resource payload that requires explicit settlement. Every successful resize relocates. The native allocator records each original client allocation by identity, length and contents at release. Forty-two successful or refused executions check all three backing resizes, duplicate owners with equal keys, the cursor path allocation, successful retry with the original incoming owners, transfer of resident owners, and exactly-once release. A further 105 entry histories compare original resident and incoming owner addresses on occupied replacement, vacant close, insertion into cached spare capacity, and refused growth followed by retry or cancellation. Both groups compare native observations and reference status/digest with a Python model. Rejected clients exercise the ticket borrow and settlement obligations.

The [map](custody.vive) and [set](set_lookup.vive) lookup clients release the independent equal query before reading the resident pair or set key, then use the borrowed resident key for a second lookup. The suite checks 2,319 original key/value address and allocation-refusal histories, 41 interpreter cases and three invalid clients. Map values in this suite require explicit settlement. [Lookup tests](check_lookup.py)

## Matched native workloads

Build and run from the commit under test. Use a free physical CPU for timing.

```sh
CC=clang CXX=clang++ RUSTC=rustc python3 bench/ordered/measure.py \
  --out /tmp/vive-ordered --source-revision "$(git rev-parse HEAD)" --cpu 30
```

The [map](ordered_map.vive) starts empty. Insert `n` word keys with distinct two-word owning payloads, attempt another `n/2` inserts with equal keys and fresh owners, then run `n` probes alternating hits and misses. Every 127th insertion selects a lower bound for a scan of up to 16 entries. A separate forward cursor scans the complete map. Both scan shapes observe both payload words and mutate one, so later removal observes those writes. Finally, take all even keys and pop the remaining entries in order. The [set](ordered_set.vive) uses word keys and the same insertion, duplicate, membership, removal and extreme-pop phases. Rust uses `BTreeMap` and `BTreeSet`. C++ uses `std::map` and `std::set`.

The [index function](order.vive) returns each key once in ordered or permuted mode for power-of-two sizes. An independent Python model constructs the permuted walk by repeated modular addition, checks every timed digest and accounts for all scan edits. The runner compares it with the Vive reference on small powers of two and with all three native programs at 4,096 and 65,536 entries. A separate untimed allocator run checks balanced frees and, for maps, exactly `n+n/2` two-word allocations in every implementation. The timed programs use the same C clock, CPU, target ISA, and four complete lifecycles per sample. Each of 24 blocks contains all three implementations, with all six orders represented once per six blocks.

`CC=gcc python3 bench/ordered/check_resident_key.py --sanitize` exercises generic resident reads. An external client projects a composite key from a visit and reads its owned words through a checked span. It compares 186 scans with a structural-order oracle. Seven rejected clients or declarations cover visibility, type, loan lifetime and mutation. [Client source](resident_key.vive)
