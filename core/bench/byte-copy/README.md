# Checked byte copy

`byte_copy` copies a borrowed byte view into the beginning of a disjoint mutable view. A short destination retains its original bytes and the output count stays vacant. An empty source succeeds with a count of zero. The four- and eight-byte paths use checked scalar loads and stores. Longer copies use the checked identity map.

From `core/`, run `lake build nativeC`. Compare the [copy implementation](../../std/byte_copy.vive) with the Reference model and a native scalar baseline.

```sh
VIVE_LIBRARY_ROOT=.. lake env lean --run bench/byte-copy/Reference.lean
CC=gcc python3 bench/byte-copy/check.py --sanitize
```

The Reference check compares complete outcomes and buffer states. The native harness places inputs next to protected pages and checks adjacent windows. For an overlapping source and destination inside one buffer use [`byte_move`](../byte-ranges/README.md).
