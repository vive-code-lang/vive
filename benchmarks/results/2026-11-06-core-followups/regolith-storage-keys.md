# Where Regolith short-key comparisons spend their time

The current Rust binding compares the original 8,185 byte-slice pairs faster than either historical Rust emitter. In the complete 7,755-call Regolith method, it recovers the pre-unification throughput within the resolution of these runs. Native Rust still runs the complete method 1.38× as fast. We retired the historical Rust load-selection investigation in #293 and kept the end-to-end problem in #294. [Original investigation](../2026-11-02-history/regolith-key-order.md) · [Remaining storage-key issue](https://github.com/vive-code-lang/vive/issues/294)

All times are nanoseconds per returned order. Each cell gives the medians from two seeds on a Xeon Platinum 8573C. The direct and complete rows use different tapes. The C++ direct control ran in the separate boundary comparison below.

| Operation | Frozen Vive, before unification | Frozen Vive, after unification | Current Vive through Rust | Native Rust | Clang C++ |
| --- | ---: | ---: | ---: | ---: | ---: |
| Compare constituent slices | 5.19 / 5.13 | 6.10 / 6.09 | 3.95 / 3.96 | 2.67 / 2.65 | 3.23 / 3.23 |
| Compare complete storage keys | 7.14 / 6.91 | 7.81 / 7.73 | 7.22 / 6.96 | 5.22 / 5.11 | 5.87 / 5.89 |

On complete keys, paired current/pre-unification ratios were 1.006 and 1.014. Their 95% order-statistic intervals were [0.987, 1.036] and [0.989, 1.027]. Paired current/native Rust was 1.383 and 1.377, and current/C++ was 1.218 and 1.203. Each participant returned the expected order for every captured input. Each Rust crate build also passed the registered LZ4 storage round trip. [Pinned storage method and tapes](../../studies/defradb/regolith_order/README.md)

## Replacing only the comparator body

A separate direct comparison kept the actual generated Rust binding, the result tag, the two borrowed input pointers and their lengths. We replaced the out-of-line Vive worker with Rust’s own slice comparison behind that exact C ABI. It took 3.88 / 3.86 ns versus 3.96 / 3.99 ns for Vive, a paired 2–3% difference. Allowing Rust to compile the same slice comparison directly into the caller took 2.65 / 2.64 ns.

A further control separated the cost of the returned success flag from the cost of calling separately compiled code. Returning a single order word across the C ABI took 3.86 / 3.86 ns. Keeping a private, out-of-line Rust comparison in the same Rust compilation took 3.42 / 3.41 ns. Their corresponding inline Rust controls took 2.67 / 2.63 ns. A narrower result alone recovered little on this tape. The next comparison worth making is a complete storage-key decision with fewer independently compiled calls. Keep the checked refusal behavior and the original partial-key fallback in that experiment.

Vive revisions were pre-unification `b5df8260c`, post-unification `36e7c6ace` (same Core tree as the original `c6014b6e7`), and current `2ad862ae0`. The complete Rust benchmark compiled the actual Regolith crate at `3c3607082` against the production dependency selection from DefraDB `76e33a06a`. Rust 1.97.1 used the crate’s release profile, including Rust LTO. The current C object was compiled separately with Clang 18.1.3 and native CPU flags. The C++ complete control used the original independent split-key implementation. Direct drivers used native CPU flags. Each seed ran 24 counterbalanced blocks in the original direct and ABI-body comparisons, and 25 in the complete and scalar-result comparisons. Construction, the warm-up pass and checking the output tape were outside the clock. These are comparator timings within the captured storage operation.

Restore the clock samples, emitted comparison units, native-boundary controls, source pins and replay steps with `python3 scripts/artifacts.py restore core-regolith-call-boundary --from release`. [Raw qualification](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/core-regolith-call-boundary-20261106.tar.gz)
