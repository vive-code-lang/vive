# Truncating and clearing a vector

`vector_truncate<T>` keeps the initialized prefix and disposes the removed suffix from front to back. `vector_clear<T>` truncates to zero. Both retain the original backing and capacity, so a subsequent fill within that capacity needs no new vector allocation. A length beyond the current size succeeds unchanged. The checker requires that removed elements permit implicit disposal and that the vector has no live loan. [Library implementation](../../std/owned_vector.vive) · [Owning-vector API](../../std/owned-vector.md)

Run `python3 core/bench/vector-truncate/check.py --sanitize` to replay 120 stock Rust histories and 1,400 native and Reference allocation histories. These include refusals during construction and refill. The runner checks original payload identities, disposal order and release of the original backing. Three negative programs exercise mandatory settlement and live borrows. The observed Rust 1.88 disposal order is a property of the pinned implementation. Rust leaves vector destruction order unspecified across releases. [Vive fixture](suffix.vive) · [Rust Drop control](stock.rs) · [Runner](check.py) · [Rust Vec guarantees](https://doc.rust-lang.org/1.88.0/std/vec/struct.Vec.html#guarantees)

The Lean results show that consuming a positioned cursor's unread elements returns exactly the original prefix, and that the returned elements form exactly the original suffix in order. On the actual Reference operations, `compact.next` transfers the first unread owner, dropping that output releases only that value, and closing the exhausted cursor returns the original capacity. The native allocation tests exercise the emitted code separately. [Proofs](Suffix.lean)

## Complete public API lifecycles

The [typed clients](workload.vive) share one plan for words and owners. Both languages reserve the same capacity, push elements through the public API, observe the last element and restore it, perform the requested shrink and refill, then pop and dispose the survivors. The inputs are words or two-word heap payloads. Each Rust and Vive run uses a common C driver. Clang 18.1.3 and Rust 1.88.0 target x86-64-v3. At 4,096 and 65,536 elements, each cell contains eight matched, order-balanced pairs. We accepted 384 of 561 attempted pairs across 48 cells. All 768 admitted children had zero sampled busy ticks on the SMT sibling and at least 98.28% CPU time relative to wall time. The allocator controls found one backing allocation, no resizes and the expected payload count in all 48 cases. [Public Vive workload](workload.vive) · [Rust workload](clock.rs) · [Paired ratios, quartiles and times](results/public-ratios.tsv) · [Allocation counts](results/allocations.tsv)

| Lifecycle at 65,536 elements | Word Vive / Rust | Heap-owning Vive / Rust |
|---|---:|---:|
| Build and drain | 0.870 / 0.871 | 1.003 / 0.954 |
| Clear, no refill | 0.710 / 0.709 | 1.025 / 1.009 |
| Truncate to half and refill | 0.839 / 0.838 | 0.873 / 0.837 |
| Clear and refill four times | 0.765 / 0.764 | 1.021 / 0.914 |
| Remove the last element and refill four times | 0.871 / 0.871 | 0.994 / 0.953 |
| Oversize truncation four times | 0.870 / 0.871 | 1.001 / 0.955 |

Each pair gives the median Vive time divided by Rust time for driver-first and kernel-first linking. These cases include building the input and disposing the survivors. For example, at 65,536 owning elements the build-and-clear medians were 2.298/2.283 ms in Vive and 2.237/2.263 ms in Rust.

An earlier diagnostic used checked `buffer.put` and `buffer.take` to fill and empty the reserved Vive vector. Its single-clear word lifecycle measured 0.181× Rust in both link orders. The measured Vive binary used wide stores in the fill, while the Rust binary used scalar pushes. Changing the Vive workload to public operations brought this ratio to 0.710/0.709. The Rust binaries and allocator counts were byte-identical between these runs. [Diagnostic ratios](results/buffer-fill-ratios.tsv)

From `core/`, run `python3 bench/vector-truncate/check.py --sanitize` and `lake env lean bench/vector-truncate/Suffix.lean` after building `vive` and `nativeC`. Select Clang 18 and Rust 1.88 through `CC` and `RUSTC`. Then run `python3 bench/vector-truncate/measure.py --out /tmp/vive-vector-suffix --cpu <free-cpu>`. Omitting `--cpu` runs the digest and allocation controls alone.

The method census covers all 43 stable inherent declarations in Rust 1.88's `Vec`, including two unsafe methods. It separates implemented operations, checked compositions, different memory interfaces, and missing operations. Trait implementations and slice methods reached through dereferencing have separate scopes. [Method census](results/rust-vec-1.88.tsv)
