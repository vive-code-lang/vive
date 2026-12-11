# Bounds checks in shrinking windows

A word span can be searched by maintaining a base and a count, probing at `base + count / 2` and subtracting the half-count on each iteration. The compiler can use an ordinary C load for that probe when it proves that every incoming path keeps the window inside the same span. The library search and the independent walk fixture use different register names, operand order and loop conditions. Neither needs an annotation.

The compiler first looks for a count halved by a word shift, an addition using that half and a load from a span. Its forward analysis then verifies a table of facts for the entire control-flow graph. Each edge entering the header must establish a new mathematical window. Copies, alternatives and unsigned arithmetic preserve only the facts justified by their exact word semantics. Moves and span opens or drops discard all facts. The proof covers both outcomes of a load. Any remaining check, including the final probe in the library search, retains its original continuation.

The [bounds search](../../../Vive/Core/Range/Search.lean) considers helpers with up to 96 instructions and 32 slots. It recognizes scalar instructions and span opens, moves and drops. Calls and other operations leave the helper's original checks in place. The checked Core and Surface semantics and the exported ABI stay the same.

In Lean, `Plan.reference_load` identifies the actual cell read, slot update and successful continuation of the original Core interpreter at an admitted load. It covers every reachable prefix in the procedure, including repeated visits to the same instruction. The theorem assumes that the index and span operands can be read in the frame. Native tests also exercise compiled pointer access, output on refusal, and allocation cleanup. [Window roles](../../../Vive/Core/WindowFacts.lean) · [Selection](../../../Vive/Core/WindowBounds.lean) · [Transfer proofs](../../../Vive/Core/WindowTransfer.lean) · [Reference proof](../../../Vive/Core/WindowReference.lean)

From `core/`:

```sh
python3 bench/optimizer/span-window/check.py
CC=gcc python3 bench/algorithms/check.py --sanitize
CC=clang CXX=clang++ RUSTC=/usr/local/bin/rustc \
  python3 bench/optimizer/paired_algorithms.py --parent /path/to/before/nativeC \
  --candidate /path/to/after/nativeC --parent-revision BEFORE --candidate-revision AFTER \
  --out /tmp/vive-window-results --cpu CPU
```

The walk fixture uses a model independent of the compiler and keeps a separate, fallible final read. Two mutations overwrite the probe or the loop-carried base. The benchmark uses the standard library's complete search entry, allocation, fill, queries and cleanup, and checks each block's accumulated result against eight times the Python oracle. Untimed runs check individual results. Each size and query order receives 24 paired blocks with eight calls per implementation. The four implementations occupy each measurement position six times.

## Search measurements

The benchmark compared compiler revision `9dcc5f5` with its parent `491013d`. The control binary was built from `86c2fde`. The intervening commits have identical compiler, runtime, library, driver and control sources. On an Intel Xeon Platinum 8573C, Vive and C++ used Clang 18.1.3 at `-O3 -march=x86-64-v3`. Rust used 1.88 with optimization level 3 and the same ISA target.

Each ratio below is the median of the 24 paired time ratios. The timestamps include sorted-array allocation and fill, all queries, the result digest and cleanup. Allocation auditing ran outside the timed calls. All four implementations made one allocation and one free on every measured workload. [384 native timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/optimizer/span-window/results/timings.tsv) · [16 allocation audits](results/allocations.tsv) · [Environment and symbol sizes](results/environment.json)

| Words | Queries | Vive µs | Vive / parent [IQR] | Vive / Rust [IQR] | Vive / C++ [IQR] |
|---:|---|---:|---:|---:|---:|
| 4,096 | Ordered | 50.49 | 0.906 [0.887, 0.946] | 0.905 [0.901, 0.931] | 0.689 [0.682, 0.709] |
| 4,096 | Mixed | 51.37 | 0.894 [0.879, 0.919] | 0.995 [0.975, 1.021] | 0.698 [0.681, 0.716] |
| 65,536 | Ordered | 1,170.24 | 0.937 [0.900, 0.960] | 0.925 [0.902, 0.969] | 0.731 [0.676, 0.749] |
| 65,536 | Mixed | 2,138.49 | 0.978 [0.957, 1.010] | 0.993 [0.966, 1.062] | 0.750 [0.722, 0.783] |

The 4,096-word ordered case beat the parent in all 24 paired blocks and Rust in 23. At 65,536 words with mixed queries, Vive beat the parent in 17 blocks and Rust in 13. The separate time medians in that last case were 2.138 ms for Vive and 2.099 ms for Rust. The optimized entry grew from 595 to 601 bytes. The parent and candidate C differ by the single interior guard.

The two compilers also built eight source entries in 24 paired trials each on CPU 88. The search export's wall-time medians were 6.260 and 6.181 ms, with a paired ratio of 0.976 [0.964, 1.002]. Across 507 compiler requests covering 135 existing example, benchmark and standard-library files and two DefraDB native adapters, only the complete search and subspan search exports changed. All 344 rejected requests kept the same diagnostics and status. [384 compiler timings](results/compile.tsv)

The integrated candidate passed the walk fixture on 336 native calls and 144 reference executions. Ten independent adversarial fixtures exercised another 7,320 native calls across GCC, Clang LTO and GCC ASan/UBSan, plus 80 interpreter observations. A separate search replay compared 73,316 native calls per compiler with Python's subspan bounds, including 672 invalid opens and 56 allocation denials, with 178 reference observations. The Lean audit covered 4,547 declarations. The local theorem concerns the reference load and its continuation. The compiled calling convention, valid host pointers and machine-code translation are exercised through native tests.
