# Compiled iterator and guarded document-window objects

On x86-64 Linux with Clang 18.1.3 and GNU binutils, run the two physical observers independently.

```sh
./benchmarks/bench study stdlib-object-vector-back
./benchmarks/bench study stdlib-object-deque-window
```

The vector observer compiles all three original C exports at `-O3 -march=x86-64-v3`, extracts their entire ELF `.text` sections and compares the emitted bytes with the three recorded 524-byte sections. The original study timed only the public expression. Its direct tail pop and raw cursor have the same compiled body. [Original results](../../../../core/bench/vector-iteration/results/back-only/RESULTS.md)

The deque observer compiles the combined, raw and split typed C units at the original component flags, including `-fPIC`, then reads the five local and exported function extents with GNU `nm`. Offsets are relative to each relocatable object's text section. The combined unit comes from `f2b60aaf9:core/bench/deque-window/results/DocQueue_push_back_window.c`. The other two units and their shared layout header come from the original Xatu `evidence/deque-window/split-entry/as-run-candidate.tar.gz`. The public `ff8eae2e1` runtime contains the original vector issuer's `values.h` Git blob and the guarded host storage header. [Original deque extents](deque/extents.json)
