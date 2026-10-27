# Checked byte copy

`byte_copy` copies a borrowed byte view into the beginning of a disjoint mutable view. A short destination retains its original bytes and the output count stays vacant. An empty source succeeds with a count of zero. The four- and eight-byte paths use checked scalar loads and stores. Longer copies use the checked identity map.

With the Core compiler built from this public tree, `lake env lean --run bench/byte-copy/Reference.lean` in `core/` matched 265 complete outcomes and buffer states. `CC=clang-18 python3 bench/byte-copy/check.py --sanitize` and its GCC 13 counterpart each passed 4,694 protected-page calls, including adjacent windows and an independent scalar implementation. The Clang run needs its matching compiler-rt libraries.
