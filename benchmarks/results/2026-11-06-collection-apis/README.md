# Borrowed collection operations

On Apple M5 Max, the current B-tree and slice operations agreed with Rust on the owner, result and refusal histories below. These are correctness checks. The guest-instruction comparisons in the original B-tree and HashMap issues retain their historical builds and inputs.

| Receiver | Revision | Observations |
| --- | --- | --- |
| B-tree removal | `4e1275bc3` | 69 map and 69 set histories against Rust and the sorted oracle, plus 366 allocation-denial and control histories in total. Removing a pair returned the resident key carrying its original payload. The checker rejected value-only removal with a mandatory key. Both borrowed operations reproduced all 12 original word-batch digests, including the ordered contents after misses and mixed removals. |
| HashMap membership | `613a3025c` | 1,722 map/set collision, resident-identity and allocation histories, 35 Reference checks and two rejected loans. The ordinary collection receiver matched the Python model across five cases at nine sizes in Vive, C++ and Rust. The seven smallest sizes also matched Reference. The home bucket is computed once and the first successful probe lends its resident to the equality check. |
| Shared slice endpoints and projected search | `88f4a2103` | All 2,145 subranges of 64 owners returned the expected endpoint descriptor addresses and payload pointers or absence. The Rust match receiver covered 16,993 cases, with 17,040 native histories and 148 mandatory-resource histories. The binary-search receiver checked 9,078 comparison ordinals against Rust, 72 Reference observations and four rejected clients, including a projected answer applied to the wrong slice. |
| Mutable slice endpoints | `7b2775ce6` | Rust 1.88, optimized C and sanitized C agreed on all 5,834 disjoint-range histories, including 172 endpoint histories. They checked callback order, edits on refusal, setup allocation failures and 30,285 releases. Reference replayed 119 histories. |

Run the owning checks from the repository root with a built Core compiler. The disjoint-slice receiver takes the Core directory and a new output directory as arguments and reads `RUSTC` and `CC` from the environment.

```sh
python3 core/bench/btree-order/check.py --sanitize
python3 core/bench/owned-collections/check.py --sanitize
python3 core/bench/borrowed-hash/check_collections.py --sanitize
python3 core/bench/owned-collections/run.py --out /tmp/vive-collections --verify-only
python3 core/bench/slice-match/check.py --sanitize
python3 core/bench/slice-search-by/check.py --sanitize
RUSTC="$(rustup which --toolchain 1.88.0 rustc)" CC=clang python3 core/bench/slice-disjoint/check.py "$PWD/core" /tmp/vive-disjoint
```

The borrowed-removal replay used the original `remove_cost.vive` with its import pointed at the current `bulk_drain.vive`. We exported both roots, linked no-op timing markers and compared the observable digests with the original table. The endpoint replay resolved each private worker by source declaration and ran the original address assertions against the current runtime header. [Removal buyer and expected digests](https://github.com/vive-code-lang/vive/tree/59542a488/benchmarks/studies/stdlib/borrowed_ordered_removal/source) · [Endpoint identity driver](https://github.com/vive-code-lang/vive/blob/ffe98f242/benchmarks/studies/stdlib/slice_endpoints/source/driver.c)

Restore the observations with `python3 scripts/artifacts.py restore stdlib-collection-api-checks --from release`. [Raw qualification data](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/stdlib-collection-api-checks-20261106.tar.gz)

[Borrowed hash removal and map projections](hash-and-iterators.md) covers the subsequent keyed removal and iterator checks.

The [scoped-sort direction comparison](scoped-direction.md) measures ordered runs and isolates the effect of worker placement on mixed keys.
