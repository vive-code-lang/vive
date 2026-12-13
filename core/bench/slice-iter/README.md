# Shared slice iteration

`slice_iter` creates a double-ended position anchored to the exact slice descriptor supplied by its caller. The two indices count the unread interval. Either end can return an original element reference or skip a requested number of elements in constant time. An excessive skip exhausts the iterator. Cloning the position copies its indices. An element reference or unread subslice can outlive either position while the original descriptor remains live. [Library](../../std/slice_iter.vive)

Open a position with `slice_iter(data)?`. `slice_iter_len(data, it)?`, `slice_iter_as_slice(data, it)?` and `slice_iter_clone(data, it)?` read both arguments. Advance with `slice_iter_next(data, edit it)?` or skip from the back with `slice_iter_nth_back(data, edit it, skip)?`. All four advancing operations edit only the position. The [shared step](step.vive) returns `&T@data`. The mandatory client closes the position's scope before reading the resident through this reference. Both the iterator and the [predicate split client](../slice-split/held.vive) use the same [settlement loop](duties.vive) for their distinct resource types.

The checker rejects a position used with the wrong slice, dropping a source while its iterator or a returned element remains live, and constructing a private position outside its module. The original GCC 13 and Clang 18 runs used 2,498 Rust cases and 2,528 native histories to exercise the ordinary and instrumented library. The native instrumentation compares the actual address read with the resident payload. Each host checked 3,243 returned views, 1,241 borrowed resident addresses and 56 Reference runs. A second client exercised unsettled elements, with 72 stock cases, 360 native custody histories and 33 Reference runs. Both clients now check the status and digest of every native history in Reference. The Lean proof covers the checked skip arithmetic and the actual Reference borrow, including exhaustion without an allocation or transfer. [Client](probe.vive) · [Mandatory resources](held.vive) · [Proof](Iterator.lean) · [Conformance harness](check.py)

## Resident traversal

The fixture builds its inputs before starting the clock. Each visited word or owning payload is compared with a borrowed resident at the middle of the input. The digest depends on that comparison. The directed cases pass their stride and starting end to one loop. The alternating case switches ends after every step. The other cases inspect a clone or exhaust the cursor with a wide skip. Reference builds the same word and owner inputs as the [chunk workload](../slice-chunks/traversal/inputs.vive). The 768 untimed executions agreed with the independent integer model, 64 small cases also ran through Reference, and all 64 timed-shape allocation controls recorded zero allocation or release calls during traversal. [Vive workload](traversal/workload.vive) · [Rust workload](traversal/stock.rs) · [Measurement driver](traversal/measure.py)

From `core/`, run `python3 bench/slice-iter/check.py --sanitize` for the custody checks and `python3 bench/slice-iter/traversal/measure.py --out /tmp/vive-slice-iter` for the untimed benchmark controls.


## Rust 1.88 timings

The table shows median Vive time divided by Rust time at 65,536 elements, with the clock linked first and then the kernel linked first. The timed region includes the call into an already prepared fixture and the whole traversal. A word occupies eight bytes. Each owning element contains a descriptor to its own two-word payload. [Paired timings, nanoseconds and quartiles](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/slice-iter/traversal/results/paired-rust.tsv) · [Allocation controls](traversal/results/allocations.tsv) · [Sources](traversal/results/sources.json)

| Operation | Words | Owners |
| --- | ---: | ---: |
| One fixed read | 1.382 / 1.311 | 1.310 / 1.262 |
| Forward | 0.876 / 0.874 | 1.121 / 1.124 |
| Reverse | 1.000 / 0.999 | 1.050 / 1.048 |
| Alternate ends | 0.897 / 0.877 | 1.108 / 1.140 |
| Repeated nth(3) | 0.835 / 1.103 | 1.008 / 1.006 |
| Repeated nth_back(31) | 0.916 / 0.917 | 1.101 / 1.081 |
| Clone, nth, read held item and original suffix length | 1.094 / 1.002 | 1.054 / 0.998 |
| Exhaust with usize::MAX | 1.389 / 1.086 | 1.223 / 1.011 |

Forward word traversal took about 77 µs for Vive and 88 µs for Rust in both layouts. Forward owning traversal took about 149 µs for Vive and 133 µs for Rust. The word result for repeated nth(3) changes direction with link order. The fixed read, clone, and out-of-range skip take only 2–4 ns each, so their ratios are especially sensitive to call and code layout. The source was measured in 64 cells at two sizes. Of 547 attempted pairs, 512 met the CPU-time and sibling-isolation criteria.

A later study improves borrowed owning-element ordering and compares the same resident scan with Rust and C++20. [Borrowed owner comparison](traversal/owner-order/README.md)
