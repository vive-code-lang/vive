# Shared deque ranges

`deque_range<T>` takes a shared deque reference and two word bounds. It returns a double-ended iterator over the half-open logical interval. It checks both bounds before adding the start to the physical head. Valid empty intervals succeed, including the interval at the end of an empty deque. Inverted or out-of-range intervals refuse. Rust also accepts inclusive and unbounded endpoints and panics on invalid bounds. [Implementation](../../std/owned_deque.vive) · [Rust 1.88 inventory](../deque-transfer/results/rust-vecdeque-1.88.tsv)

The cursor reuses the ordinary borrowed deque iterator. The [owner](probe.vive) and [mandatory resource](held.vive) clients select either end with the [same helper](ends.vive). The latter drops the cursor before reading the yielded payload. The original deque owns the elements while the cursor and its yielded references are live. The probe retains an element reference after dropping the cursor, observes its original allocation, then explicitly releases both obligations. The Lean lemmas establish that rebasing preserves physical position, both endpoints stay in bounds, and the sum for a live element fits in an unsigned machine word. [Probe](probe.vive) · [Mandatory resource](held.vive) · [Arithmetic proofs](Range.lean)

Each GCC 13 and Clang 18 sanitizer build matched 5,704 Rust ranges, checked 6,004 histories with both pristine and observed native C, and compared 89 with the Reference machine. A hook at the checked element reader matched 4,944 original ring slots and payload addresses. The suite also exercised 260 allocation failures, three rejected loans, and 450 histories with explicitly released resources. Run `python3 bench/deque-range/check.py --sanitize` from `core/`. [Checks](check.py)

## Resident traversal

The benchmark constructs the deque with checked Vive code or Rust 1.88, sets aside the same middle element as a pivot, and times only the query. The [driver](resident/measure.py) resolves the constructor, traversal and release symbols from the manifest that accompanies the generated C. The wrapped layout pushes the first quarter in reverse onto the front so its logical order equals the contiguous layout. Each element comparison contributes to the output. Both payloads use the same keys. The owning element holds two heap-allocated words. [Vive workload](resident/workload.vive) · [Rust workload](resident/stock.rs) · [Fixture](resident/fixture.c)

The table shows paired Vive/Rust ratios at 65,536 elements for a wrapped deque. The interior scans cover the middle three quarters, including both physical segments.

| Traversal | Words, clock first | Words, kernel first | Owners, clock first | Owners, kernel first |
| --- | ---: | ---: | ---: | ---: |
| Interior forward | 1.240 | 1.241 | 0.892 | 0.886 |
| Interior reverse | 0.999 | 0.999 | 0.957 | 0.961 |
| Alternating ends | 1.029 | 0.918 | 0.965 | 0.960 |
| Whole range forward | 1.241 | 1.242 | 0.896 | 0.893 |

The forward interior word scan took roughly 82 µs in Vive and 66 µs in Rust. For owning values it took 103 µs and 116 µs. Empty and singleton queries take only a few nanoseconds. The 128-cell study admitted 1,024 of 1,295 pairs, with at least 98.0% CPU/wall per admitted child and zero busy ticks on the sibling. The selected source rebuilt the same eight timed executables. [Ratios](results/range-ratios.tsv) · [Protocol](results/range-protocol.json) · [Source lineage](results/source-lineage.json)

Run `python3 bench/deque-range/resident/measure.py --out /tmp/vive-range` for the digest and allocation controls. Add `--cpu ID` to time both arms on an available isolated core. The functional run matched 1,536 prebuilt native and Rust outputs, 128 Reference cases, and 128 allocation-audit rows with zero allocations during the query. The original clock's [samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/deque-range/results/range-samples.jsonl.gz) and [groups](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/deque-range/results/range-groups.jsonl.gz) retain their source and process IDs.
