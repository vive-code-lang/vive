# Counted loops over byte views

The C backend recognizes a checked loop that reads at least two borrowed byte views at the same word index. The inclusive limit stays fixed, the index advances by the element width, and the straight-line body may set private words or compute word arithmetic. At least one private accumulator must already satisfy the low-word analysis. The source program needs no annotation.

The emitted fast path checks that the last element fits in each view and that advancing past it cannot wrap a word. It executes groups of eight iterations in source order, then a scalar tail. If any guard fails, the original loop still performs its successful prefix and takes the original failure edge. The two views may overlap. The current target is speed-optimized x86-64 GCC. Its worker enables the loop vectorizer and keeps the eight lanes together until vectorization. Clang, size builds and other targets use the scalar source.

The Lean plan records the original header, increment, latch, success and failure targets. The proof connects selected reads to the reference machine, preserves all other slots and memory, and proves that the block and tail visit the original sequence without word overflow. The native emitter and C backend are evaluated separately. [Loop selection](../../../Vive/Values/StripLoop.lean) · [Reference proofs](../../../Vive/Values/StripLoopBounds.lean)

Run `python3 bench/optimizer/strip-loops/check.py --cc gcc-13 --cc clang-18` from a built Core checkout. Each of five layouts exercises 2,037 cases against the reference machine. The C runs also pass overlapping views backed by the same storage. Failed reads report the completed sum, counter and last successfully read operand. [Source](prefix.vive) · [Numerical oracle](check.py)
