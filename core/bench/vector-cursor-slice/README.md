# Borrowing the unread part of a vector cursor

`vector_into_slice<T>` and `vector_drain_slice<T>` borrow the elements that the consuming iterator or drain can still yield. For example, after taking the front and back of `[a, b, c, d]`, either cursor lends `[b, c]` in that order. On exhaustion it lends an empty slice. A caller can read an element or form a subrange, then drop the loans and resume consuming. The elements can require explicit settlement. [Library procedures](../../std/vector_into_iter.vive) · [Rust IntoIter](https://doc.rust-lang.org/1.88.0/std/vec/struct.IntoIter.html#method.as_slice) · [Rust Drain](https://doc.rust-lang.org/1.88.0/std/vec/struct.Drain.html#method.as_slice)

The library uses the existing checked `slice.open` operation on an owned or shared compaction cursor. The start is relative to the next unread element, even when a kept prefix and front holes precede it. A successful nonempty native view points directly to that element in the retained allocation. Opening the view takes constant time and makes no allocation. Empty native views have length zero and a null data pointer. The Reference evaluator materializes the entire unread list as an array before it projects a range, so even a small view takes time proportional to the unread length there. [Native helper](../../runtime/values.h) · [Reference operation](../../Vive/Values/Reference/Operations.lean)

## Ownership and bounds

The Lean proof covers representable relative and absolute bounds, both source forms on the actual Reference operation, preservation of the frame on refusal, and element lookup in the projected unread sequence. Native pointer behavior has separate executable checks. The positive Core fixture keeps a descendant live while another cursor advances. The negative fixture attempts to close the original cursor with an empty slice still live. [Proof](View.lean) · [Independent cursor example](../../spec/examples/compact-unread-slice.vive) · [Rejected close](../../spec/examples/compact-slice-release.vive)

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

From `core/`, build `lake build vive nativeC Vive.Values.Compaction`, run `lake env lean bench/vector-cursor-slice/View.lean` and `python3 bench/vector-cursor-slice/check.py --sanitize`. Set `CC` and `RUSTC` to the host compiler and Rust 1.88 executable. Run `python3 bench/vector-cursor-slice/measure.py --out /tmp/vive-cursor-slice` for numerical and allocation controls, and add `--cpu <free-cpu>` for timings.
