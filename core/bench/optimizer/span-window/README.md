# Bounds checks in shrinking windows

A word span can be searched by maintaining a base and a count, probing at `base + count / 2` and subtracting the half-count on each iteration. The compiler can use an ordinary C load for that probe when it proves that every incoming path keeps the window inside the same span. The library search and the independent walk fixture use different register names, operand order and loop conditions. Neither needs an annotation.

The compiler first looks for a count halved by a word shift, an addition using that half and a load from a span. Its forward analysis then verifies a table of facts for the entire control-flow graph. Each edge entering the header must establish a new mathematical window. Copies, alternatives and unsigned arithmetic preserve only the facts justified by their exact word semantics. Moves and span opens or drops discard all facts. The proof covers both outcomes of a load. Any remaining check, including the final probe in the library search, retains its original continuation.

The analysis currently considers helpers with up to 96 instructions and 32 slots. It recognizes scalar instructions and span opens, moves and drops. Calls and other operations leave the helper's original checks in place. The checked Core and Surface semantics and the exported ABI stay the same.

In Lean, `Plan.reference_load` identifies the actual cell read, slot update and successful continuation of the original Values interpreter at an admitted load. It covers every reachable prefix in the procedure, including repeated visits to the same instruction. The theorem assumes that the index and span operands can be read in the frame. Native tests also exercise compiled pointer access, output on refusal, and allocation cleanup. [Analysis and code selection](../../../Vive/Values/WindowBounds.lean) · [Reference proof](../../../Vive/Values/WindowReference.lean)

From `core/`:

```sh
python3 bench/optimizer/span-window/check.py
CC=gcc python3 bench/algorithms/check.py --sanitize
CC=clang CXX=clang++ RUSTC=/usr/local/bin/rustc \
  python3 bench/optimizer/span-window/benchmark.py --parent /path/to/before/nativeC \
  --candidate /path/to/after/nativeC --parent-revision BEFORE --candidate-revision AFTER \
  --out /tmp/vive-window-results --cpu CPU
```

The walk fixture uses a model independent of the compiler and keeps a separate, fallible final read. Two mutations overwrite the probe or the loop-carried base. The benchmark uses the standard library's complete search entry, allocation, fill, queries and cleanup, and checks every timed digest against Python's lower bound. Each size and query order receives 24 paired blocks with eight calls per implementation. The four implementations occupy each measurement position six times.
