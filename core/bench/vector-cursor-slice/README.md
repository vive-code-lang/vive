# Borrowing the unread part of a vector cursor

`vector_into_slice<T>` and `vector_drain_slice<T>` borrow the elements that the consuming iterator or drain can still yield. For example, after taking the front and back of `[a, b, c, d]`, either cursor lends `[b, c]` in that order. On exhaustion it lends an empty slice. A caller can read an element or form a subrange, then drop the loans and resume consuming. The elements can require explicit settlement. [Library procedures](../../std/vector_into_iter.vive) · [Rust IntoIter](https://doc.rust-lang.org/1.88.0/std/vec/struct.IntoIter.html#method.as_slice) · [Rust Drain](https://doc.rust-lang.org/1.88.0/std/vec/struct.Drain.html#method.as_slice)

The library lends the whole unread sequence with `borrow.place`. For a subrange, `slice.open` checks the start and count against the unread length. Both accept an owned or shared compaction cursor. A nonempty native view points into the retained allocation at the read position plus the relative start. Opening it takes constant time and makes no allocation. An empty native view has a null data pointer. Reference materializes the entire unread list as an array even for a small view. [Whole loan](../../Vive/Core/Reference/Views.lean) · [Checked subrange](../../Vive/Core/Reference/Operations.lean) · [Native helper](../../runtime/vive_buffers.h)

In [the typed probe](view.vive), `scan` opens a child slice over
the borrowed interval. Each iteration lends a member and its payload.
The child and its loans end before the next transfer. The [lifecycle
client](workload.vive) fills the initial capacity with public pushes and
uses the same traversal for consuming iterators and drains.

## Ownership and bounds

The [subrange proof](View.lean) covers representable relative and absolute bounds, both Reference source forms, the unchanged frame on refusal and element lookup. The [whole-worker proof](../../../proofs/lean/ViveProofs/Renderer/Compaction/Into.lean) relates the unread sequence to the C worker's returned address and length. The native observer compares that descriptor with a checked projection when the caller opens a child slice. The [positive Core fixture](../../spec/examples/compact-unread-slice.vive) keeps a descendant live while another cursor advances. The [negative fixture](../../spec/examples/compact-slice-release.vive) attempts to close the original cursor with an empty slice still live.

The joined compiler was built from `a3f54bf4` with Lean 4.19. Each of GCC 13 and Clang 18 with ASan and UBSan matched 1,472 stock Rust histories, 16,622 allocation and settlement histories, and 250 Reference observations on the `e71f3165` source. A native observer checked original storage addresses and 8,504 payload reads per compiler. Nonempty views included 1,046 opens over front holes. Six empty views used a null original backing. The raw cases also included 1,180 refused opens. [Vive fixture](view.vive) · [Rust oracle](stock.rs) · [Address observer](audit.c)

The four original rejections cover dropping a parent reference, dropping a parent slice, declaring the wrong return origin and using the wrong element type. In the first two, the diagnostic precedes the attempted cursor advance. The `29f5259e` controls also reach the actual front and back advances with a live loan. [Checker and settlement cases](check.py)

## Complete public lifecycles

The clock starts before building the vector and stops after disposing the yielded items, survivors and backing. Endpoint modes read the first and last unread payload through the slice at each step, including twice for a singleton. Each comparison uses public APIs in both languages, stock Rust 1.88, Clang 18.1.3 and x86-64-v3. A separate Python model predicts every digest. Reference checks use sizes through 17. Both release layouts matched the digest through 65,536, and every measured workload used one vector backing, zero resizes and the expected payload allocations. [Vive workload](workload.vive) · [Rust workload](clock.rs) · [Digest and clock](measure.py) · [Allocator observations](results/allocations.tsv)

| Mode | Lifecycle at 65,536 elements | Word Vive / Rust | Heap-owning Vive / Rust |
|---|---|---:|---:|
| 0 | Build and pop | 0.814 / 0.810 | 0.965 / 0.963 |
| 1 | IntoIter forward, view length | 1.184 / 1.178 | 1.013 / 1.042 |
| 2 | IntoIter alternating, both endpoints | 0.917 / 0.919 | 1.136 / 1.140 |
| 3 | Full Drain forward, view length | 1.200 / 1.197 | 1.073 / 1.079 |
| 4 | Interior-half Drain alternating, both endpoints | 1.050 / 1.044 | 1.064 / 1.061 |
| 5 | Prefix-half Drain, close after one yield | 1.196 / 1.192 | 1.046 / 1.062 |
| 6 | Empty middle Drain | 0.816 / 0.818 | 0.967 / 0.969 |

The two columns report median Vive/Rust elapsed ratios in driver-first and kernel-first link order. On `e71f3165`, 448 of 522 attempted pairs met the admission rule across 56 workload, size, type and link-order combinations. Each of the 896 admitted children had at least 98.41% CPU time relative to wall time and zero sampled busy ticks on its SMT sibling. At 65,536 elements, alternating IntoIter endpoint reads took about 8% less time than Rust for words and 14% more for heap owners. Full forward traversal measuring only slice length took about 18–20% more for words. These are whole lifecycles. [All times and quartiles](results/ratios.tsv)

### C++20 and Rust on the same clock

The C++ control reserves a `std::vector`, borrows its unread elements through `std::span`, and moves each yielded item from the requested end. Draining erases the selected range once, including when the caller stops after one item. Owned elements use one `std::unique_ptr<std::array<uint64_t, 2>>` per payload. All three arms use the same C clock and independent digest. Clang 18 and GCC 13 each passed 504 complete executions, 56 Reference cases and 84 allocation histories. At the two measured sizes all three arms allocated one backing, zero resizes and the expected number of 16-byte payloads. [C++ workload](clock.cpp)

On Core `fd05c728`, each cell ran all six orders of Vive, Rust 1.88 and C++20. Clang 18.1.3 compiled Vive's emitted C and the C++ arm at `-O3 -march=x86-64-v3` with libstdc++ 14. Of 390 attempted groups, 336 were admitted across 56 cells. Each of the 1,008 admitted processes had at least 99.32% CPU time relative to wall time and zero busy ticks on its SMT sibling.

| 65,536 elements | Vive / Rust, words | Vive / C++, words | Vive / Rust, owners | Vive / C++, owners |
|---|---:|---:|---:|---:|
| IntoIter forward, view length | 1.179 / 1.178 | 2.249 / 1.854 | 1.015 / 1.043 | 1.014 / 1.013 |
| IntoIter alternating, both endpoints | 0.916 / 0.916 | 1.075 / 1.003 | 1.127 / 1.129 | 1.119 / 1.122 |
| Full Drain forward, view length | 1.200 / 1.193 | 2.244 / 1.842 | 1.064 / 1.082 | 1.025 / 1.014 |

Each pair gives driver-first, then kernel-first elapsed ratios. For simple word loops the C++ results depend substantially on link order. The tables include both layouts, all seven modes, both element counts, absolute times and quartiles. [Vive / Rust](results/fd05-vive-rust.tsv) · [Vive / C++](results/fd05-vive-cpp.tsv)

### Reading the cursor's own length

`compact.len` lets the consuming iterator read its unread extent without maintaining another counter. The Reference representation stores one length per cursor and proves that it counts the unread elements. The reviewed source `e077e698` has the same Git tree as the joined build used to verify both C files and all eight GCC/Clang executables against the timed implementation at `581e3f8b`. [Reference representation](../../Vive/Core/Compaction/Unread.lean)

The comparison timed five implementations on one CPU: the existing Vive library at `c9266b03`, the single-state cursor, a control that kept the library counter for explicit length calls, Rust 1.88, and Clang 18 C++20. Each of 36 cells ran ten orderings. Every implementation occupied each position twice and followed each other implementation twice. Of 423 attempted groups, 360 passed whole-group admission. All 1,800 admitted runs matched the model, had zero sampled busy ticks on the SMT sibling and reached at least 99.44% CPU time relative to wall time.

| 65,536 words | New / previous Vive | New / Rust | New / C++ |
|---|---:|---:|---:|
| IntoIter forward, view length | 0.782 / 0.783 | 0.923 / 0.924 | 1.763 / 1.452 |
| IntoIter alternating, both endpoints | 1.077 / 1.076 | 0.987 / 0.987 | 1.159 / 1.080 |
| Full Drain forward, view length | 0.788 / 0.784 | 0.943 / 0.937 | 1.758 / 1.457 |
| Interior-half Drain alternating, both endpoints | 1.049 / 1.053 | 1.096 / 1.102 | 1.356 / 1.223 |

Ratios compare elapsed times within the same group. Each pair gives driver-first and kernel-first link order. The complete table includes owners, absolute medians per lifecycle, and both interquartile bounds. [Matched elapsed measurements](results/unread-extent.tsv)

From `core/`, build `lake build vive nativeC Vive.Core.Compaction`, run `lake env lean bench/vector-cursor-slice/View.lean` and `python3 bench/vector-cursor-slice/check.py --sanitize`. Set `CC`, `CXX` and `RUSTC` to the C, C++20 and Rust 1.88 compilers. Run `python3 bench/vector-cursor-slice/measure.py --out /tmp/vive-cursor-slice` for numerical and allocation controls, and add `--cpu <free-cpu>` for timings.
