# Linked collection and loop-version footprints

On a Xeon Platinum 8573C, the source-built historical Core issuers, Ubuntu Clang 18.1.3, Rust 1.95.0 and GNU binutils 2.42 reproduced all **20 linked collection executable extents and 24 linked loop-version symbol extents exactly**. The six providers include each panel's original compiler pair, Clang++, Rust, and Core before and after unification. The full runs completed 80 collection histories and 22,644 transform histories across all providers. [Collection receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/optimizer/core-collection-linked-text.json.gz) · [Transform receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/optimizer/core-loop-version-symbols.json.gz)

## Complete collection executables

Each row is a separate linked executable. The checked Core application column sums the retained `.text*` sections of the partially linked application object before adding the driver and runtime. Rust linked its standard library into the executable. The C++ executable's shared libraries are outside its ELF `.text` section.

| Application | Historical Core .text, old → optimized | Clang++ .text | Rust .text | Core .text, before → after unification | Core application object, before → after |
| --- | ---: | ---: | ---: | ---: | ---: |
| Vector | 2,852 → 2,500 | 1,649 | 231,729 | 2,516 → 2,372 | 648 → 787 |
| Reserved vector | 2,884 → 2,516 | 1,649 | 231,729 | 2,532 → 2,388 | 663 → 803 |
| Deque | 3,220 → 2,852 | 3,041 | 232,065 | 2,868 → 2,596 | 1,000 → 1,014 |
| Map | 4,852 → 4,116 | 3,857 | 234,033 | 4,132 → 5,732 | 2,392 → 4,146 |
| Reserved map | 4,884 → 4,148 | 3,857 | 234,033 | 4,164 → 5,764 | 2,424 → 4,178 |

Unification adds 1,754 application bytes in both map programs and 1,600 bytes to each final executable. The final link recovers 154 bytes elsewhere. Vector and deque application objects grow too, while their final images shrink. In the full map's partially linked object, the old collection wrapper and four retained procedure bodies total 2,392 bytes. The new entry and two retained private procedures total 4,146 bytes. The source exercises the same initialization, inserts, gets, updates, removals and cleanup in every provider. Core's injected allocation refusal also passed in every role. [Collection footprint issue #159](https://github.com/vive-code-lang/vive/issues/159)

## Linked transform symbols

| Original panel | Original Core symbol, old → optimized | Clang++ transform | Rust transform | Core symbol, before → after unification |
| --- | ---: | ---: | ---: | ---: |
| First raw transform | 198 → 610 | 287 | 654 | 411 → 411 |
| Normalized raw transform | 610 → 411 | 287 | 654 | 411 → 411 |
| Equality raw transform | 623 → 646 | 287 | 654 | 646 → 646 |
| Normalized copied frame | 538 → 787 | 287 | 654 | 787 → 1,342 |
| Equality copied frame | 628 → 786 | 287 | 654 | 786 → 1,344 |

Each copied-frame C++ and Rust executable also contains a 621-byte `vive_transform_frame` adapter. The three raw-buffer Core entries preserve their symbol sizes across unification. In each copied-frame executable, linked `.text` increases from 2,789 to 3,205 bytes and static packed-add sites increase from 12 to 24.

Bypassing the compiler-generated disjoint fast path leaves a 538-byte scalar checked frame before unification. After unification, the same control retains a vectorized checked path with 12 packed-add sites and a 1,060-byte frame. Disabling Clang's loop and SLP vectorizers narrows the normalized symbol difference to 813 → 915 bytes. At that setting the full linked executable shrinks from 2,837 to 2,821 bytes across unification. All 237 histories per role and header passed each control. The original compiler fast path and the checked fallback both contribute vector code after unification. These static observations leave the throughput tradeoff for a one-path lowering open. [Stock and controlled products](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/optimizer/core-loop-version-symbols.json.gz)

[Reproduction commands and measurement boundaries](../../../../studies/core/optimizer_sizes/README.md)
