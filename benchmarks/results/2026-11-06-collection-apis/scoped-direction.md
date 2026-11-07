# Detecting ordered runs in a scoped sort

Unstable slice sorting now finds the first unequal pair, then scans for the one comparison that would break that direction. Each adjacent comparison uses the shared read-only slice helper, which releases both borrows on either comparator exit. The change applies to every element type and comparator policy. On a 65,536-word ascending input it reduces elapsed time from about 73 to 18.4 µs on Xeon and from about 32 to 15.3 µs on M5 Max. [Implementation](https://github.com/vive-code-lang/vive/commit/5623ee243) · [Scoped-sort issue](https://github.com/vive-code-lang/vive/issues/219)

The table gives paired time ratios. A value below one is faster. Ranges span two seeds and, on Xeon, the two original physical link layouts. Each row sorts the full initialized child of 65,536 words with an ascending comparator. Allocation, filling and draining the vector are outside the clock.

| Input | CPU | New / prior Vive | New / Rust |
| --- | --- | ---: | ---: |
| Ascending | Xeon | 0.251–0.252 | 0.991–1.000 |
| Descending | Xeon | 0.417–0.592 | 0.857–2.066 |
| 97 repeating keys | Xeon | 1.019–1.025 | 3.717–3.793 |
| Nearly sorted | Xeon | 1.000–1.002 | 0.145–0.148 |
| Ascending | M5 Max | 0.475–0.477 | 0.999–1.012 |
| Descending | M5 Max | 0.577–0.584 | 1.133–1.138 |
| 97 repeating keys | M5 Max | 1.052–1.054 | 3.615–3.633 |
| Permutation | M5 Max | 1.003–1.006 | 2.082–2.106 |
| Nearly sorted | M5 Max | 0.981–1.012 | 0.086–0.087 |
| All equal, held out | M5 Max | 0.593–0.614 | 1.286–1.315 |
| Descending groups of eight equal words, held out | M5 Max | 0.555–0.563 | 0.060 |

We also tried one loop that kept the disallowed order in a word. The full ascending sort used 720,949 guest instructions, compared with 1,179,695 in the prior library, 458,808 with separate ascending and descending loops, and 458,779 in Rust. The two explicit loops share the element access and comparator call. On descending data, including reversal, their count was 671,823 versus 1,458,242 in the prior library and 507,941 in Rust.

## Why the 97-key result moved

On M5, the change moved the following recursive sort worker by 40 bytes. We retained the two normal executables, then relinked old and new code at two matched worker addresses. All 311 machine instructions of that worker were byte-identical within each matched pair. Across 24 balanced blocks per seed, normal new/prior ratios were 1.063 and 1.065. Moving the old worker alone reproduced the increase at 1.062 and 1.060. At the two matched addresses, new/prior ratios were 0.998/0.993 and 1.009/1.007.

That explains the M5 movement on this input. Sorting the mixed keys still takes roughly 3.6× Rust on M5 and 3.7–3.8× on Xeon. Xeon executed 7,370,025 instructions versus 7,370,134 before and 4,451,598 in Rust. The open mixed-sort investigation should measure partition and insertion work with placements matched. [Mixed-sort issue](https://github.com/vive-code-lang/vive/issues/220)

## Behavior and reproduction

Each Vive candidate passed 14 original whole-vector captures, covering both comparator directions and the untouched sibling, plus eight all-equal and empty/short child captures. All 3,264 original owning inputs produced byte-identical output between the prior and selected libraries under both optimized and ASan/UBSan builds. They covered 112,256 original residents, 648 comparator refusals and 704 invalid cuts with zero sort-time allocations. Core Reference passed the 128 original modeled cases. The historical issuer’s native text differs from current-before-change on 67 successful histories and 49 refusals. We preserved current order, digest and allocation traces in every one and checked sorted ranks, the untouched sibling, ownership and the independently computed refusal outcome.

The Xeon used Clang 18.1.3, rustc 1.88.0 and the original x86-64-v3 flags. Each seed admitted eight paired blocks per workload and link placement, with the driver on logical CPU 14 and no busy ticks on sibling 15. The M5 used Apple Clang 21.0.0, rustc 1.88.0, native CPU flags and twelve counterbalanced blocks per workload and seed. The archived qualification includes both trial implementations, held-out generators, guest counts, exact-address controls and every recorded sample. Restore it with `python3 scripts/artifacts.py restore stdlib-scoped-direction --from release`. [Original corpus and clock protocol](https://github.com/vive-code-lang/vive/tree/abaafd243222a263b38777d2bbb860b7aed175b7/benchmarks/studies/stdlib/scoped_sort) · [Raw qualification](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/stdlib-scoped-direction-20261106.tar.gz)
