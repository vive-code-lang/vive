# Required word spans at the host boundary

When the first instructions of an exported procedure load fixed indices of the same span, the compiler can infer the minimum input length. Each success must lead to the next instruction, the span must be a live host argument, and the common failure edge must immediately return false. A preceding write, a faulting failure edge, and a recovery that returns a value keep their original ordering.

For an eligible span, the public wrapper checks its minimum and maximum representable word counts with one unsigned interval comparison. It also checks alignment, validates the full byte range, and rejects aliases with outputs or mutable views. If a single span has no required minimum and reachable code reads a literal word index, the wrapper skips the span’s pointer and overlap checks when its count is zero. Output validation still runs, and the checked procedure determines whether an empty input succeeds. Dynamic-index searches retain their existing wrappers.

`EntryMinimum.refuses` in [LoadRuns.lean](../../../Vive/Core/Optimize/LoadRuns.lean) follows the reference instructions through the first missing read and the root refusal, with unchanged memory and an explicit fuel bound. [`unsigned_between`](../../../Vive/Core/ByteRanges/Overlap.lean) proves the interval comparison. [`requiredCount_iff` and `empty_view_checks`](../../../Vive/Core/ByteRanges.lean) explain which counts the wrapper accepts and what it can skip for an empty view. The C tests exercise two result words, overlapping pointers, an oversized count, an unaligned pointer, and a write that must survive a later refusal.

From `core`, run the reference and native cases with the repository’s toolchain.

```sh
lake build
lake env lean Audit.lean
lake env lean --run bench/optimizer/entry-spans/reference.lean
CC=gcc python3 bench/optimizer/entry-spans/check.py --counts
CC=clang python3 bench/optimizer/entry-spans/check.py --counts --sanitize
```

[Measured results](RESULTS.md) include the empty-input regression and separate Rust and C++ controls.

The [fixed-read timing driver](../fixed-loads/README.md) accepts `--short-frames` to include empty and truncated limit and cursor inputs.
