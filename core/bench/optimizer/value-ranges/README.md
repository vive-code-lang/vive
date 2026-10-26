# Ranges for checked word loads and stores

The Values compiler can remove a word load or store guard when the program has already established that its cursor is below the current storage length. A length read can establish the limit directly. For loops with several independent limits, the compiler can also test those limits at entry and compile a version that uses ordinary C loads and stores.

A certificate tracks one storage slot, cursor and exclusive limit. The transfer rules record which of those observations survive each instruction. A successful unsigned comparison establishes the cursor bound. Writing a word to an owner preserves its extent. A call can replace every argument on either return edge, including an argument that names an owner. The reference proof uses the interpreter's actual argument moves and ordered return writes. At a join the compiler retains only facts established by every predecessor. An unmodelled instruction clears its facts. [Analysis](../../../Vive/Values/RangeFacts.lean) · [Reference load and store proofs](../../../Vive/Values/RangeReference.lean)

The compiler considers up to eight cursor relations in a procedure with at most 96 instructions and 32 slots. It generates a second body only when at least two distinct entry bounds justify useful loop checks. If every test uses the same limit slot, a failed test falls through to the original checked body. With distinct limits the compiler outlines that body to keep the valid merge loop small. That matters when a loop has already stored one output before a second output refuses the same element. The compiler also uses the [shrinking-window analysis](../span-window/README.md) for loops that recompute their midpoint.

The fixtures exercise two different caller boundaries. `walk.vive` observes the stores that precede a refusal, including when a nested call changes a cursor, limit or owner. `split.vive` writes tag and payload columns in order. Its complete export allocates and fills the input, runs the transform, reads both outputs into a digest and releases its owners. The already-owned measurement calls the generated internal worker through the same clock for each implementation. It checks both columns after timing, including the last tag when the payload column ends first.

Run from `core/` with built parent and candidate compilers.

```sh
CC=gcc python3 bench/optimizer/value-ranges/check.py --compiler .lake/build/bin/nativeC
CC=clang CXX=clang++ RUSTC=/usr/local/bin/rustc \
  python3 bench/optimizer/value-ranges/measure.py --parent /path/to/before/nativeC \
  --candidate /path/to/after/nativeC --parent-revision BEFORE --candidate-revision AFTER \
  --cpu CPU --out /tmp/vive-column-results
CC=clang CXX=clang++ RUSTC=/usr/local/bin/rustc \
  python3 bench/optimizer/paired_algorithms.py --workload stable --parent /path/to/before/nativeC \
  --candidate /path/to/after/nativeC --parent-revision BEFORE --candidate-revision AFTER \
  --cpu CPU --out /tmp/vive-sort-results
```
