# Scoped mutable slice sorting

`slice_sort_unstable_by<P,T>` sorts either child lent by `split.call`. The caller supplies a shared policy. Its comparison method borrows both residents and returns an opaque `Ordering`. A comparator may refuse after some swaps. Every original element stays in the selected child, and its sibling retains its original order. A read view of the child must end before a swap and cannot escape the callback. [Algorithm](../../std/slice_unstable_by.vive) · [Ordering](../../std/ordering.vive) · [Owning receiver](owners.vive)

At `8a754a95`, 3,264 owning Rust/Vive histories include 648 comparator refusals and 704 invalid cuts. Across 112,256 observations of original allocations, the receiver found no lost owner or allocation during the sort. On 86 refusals the selected child had already changed order. The Reference machine ran 128 of these histories. The word receiver at `f3043df7` covered 1,380 histories, including 100 with 65,536 elements, and 160 Reference histories. The checker rejected an escaping view and a write while the read view was live. [Owning comparison](check_owners.py) · [Word comparison](check_words.py) · [Rejected callers](rejected)

Rust 1.88 also called the Vive implementation through generated owning bindings. A safe Rust client creates a vector, pushes, sorts one child and pops every value. The optimized and fatal-sanitizer providers each passed 312 Rust comparisons, including rejected cuts. Two cases move a populated vector to another thread and exercise the generated destructor there. The measured native `Words` control was 24 bytes with 8-byte alignment on this target. [Vive entry points](host.vive) · [Rust client](host_client.rs) · [Native build and run](check_host.py)

The following medians cover sorting only on one Intel Xeon Platinum 8573C core. Each of the two code layouts had eight admitted Rust/Vive pairs. The 112 admitted pairs had zero sibling ticks. Both implementations consumed the same data, and construction and drain were outside the timer. These figures describe the `f3043df7` workload and the sorter at `8a754a95`. [Timed receiver](prepare_clock.py) · [Instruction receiver](profile.py)

| Input, 65,536 words | Vive time across layouts | Rust time across layouts |
| --- | ---: | ---: |
| Ascending | 88.5–117.5 µs | 22.3 µs |
| Descending | 98.7–99.1 µs | 32.9–54.8 µs |
| 97 distinct keys | 1.381–1.398 ms | 0.364–0.365 ms |
| Full-width permutation | 2.968–3.006 ms | 0.975–0.977 ms |
| Adjacent swaps every 32 positions | 1.458–1.461 ms | 0.684–0.699 ms |

Run `check_words.py`, `check_owners.py` or `check_host.py` with `--issuer <built-core> --out <new-directory>`. Set `CC` to a sanitizer-capable Clang and `RUSTC` to Rust 1.88. Use the issuer's Lean library for the Reference checks.
