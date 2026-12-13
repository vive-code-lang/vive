# Hash-table reserve and shrink

A map or set can reserve room for additional live entries, shrink to a lower bound, or shrink to fit. The capacity never falls below the number of live entries. A floor above the existing capacity leaves the table alone. Empty maps retain at least six entries of capacity and empty sets retain at least four. Rust allows a collection to keep spare room after shrinking. Vive returns a single error exit on overflow or allocation refusal. [Map](../../std/owned_hash_map.vive) · [Set](../../std/owned_hash_set.vive)

The map allocates its replacement before moving any bucket. It uses the resident's saved hash to find a vacant destination and moves the complete bucket. The set allocates both replacements before taking any key, then rebuilds its bucket directory while packing the surviving keys in their previous physical order. A set key must support structural hashing. A map can relocate a value that needs explicit settlement, and neither collection may resize while a shared root is live. [Refusal and custody cases](check.py) · [Stock comparison](stock.rs)

On the original candidate at `dc16e4c9`, GCC 13 and Clang 18 each passed the following cases under ASan and UBSan. The word cases compare public membership and capacity guarantees on Rust 1.88. The owning cases track each original allocation through resize, refusal and release. The proof covers five local facts about spare map capacity, set destinations, checked resident transfer, vacant transfer and packed order. [Reference proofs](Resize.lean) · [Native observer](audit.c)

| Per C compiler | Map | Set |
| --- | ---: | ---: |
| Rust word comparisons | 900 | 900 |
| Native word and owner histories | 1,415 | 1,504 |
| Reference histories | 33 | 40 |
| Original owner releases | 1,681 | 2,922 |
| Resize refusals | 104 | 124 |

From `core/`, run the [resize histories](trace.vive.in) and verify the
[timed clients](lifecycle.vive.in) in both link orders. Choose a fresh
output directory for the second command.

```sh
python3 bench/hash-resize/check.py --sanitize
python3 bench/hash-resize/measure.py --out /tmp/hash-resize
```

The clients use `std.map` and `std.set`. Starting empty acquires no
backing. The first nonempty reservation acquires one map allocation
or two set allocations. The [driver](measure.py) verifies allocation
histories and digests before any timing. Add `--cpu N` to time
construction, reservation, hashing, relocation, observation and destruction
as a complete lifetime. For the checked word operations and their
instruction bounds, see [map and set coverage](../../std/map.md#check-a-word-operation).

## Performance

At 65,536 initial entries the table reports median paired Vive/Rust lifetime ratios in clock-first and kernel-first link order. Values below one mean Vive took less time. Both implementations use the same key/value payload, reserve, remove and refill decisions for each workload. Rust uses its default randomized hasher and Vive uses its structural key implementation. These measurements include construction, hashing, removals, resize and destruction.

| Workload | Map words | Map owners | Set words | Set owners |
| --- | ---: | ---: | ---: | ---: |
| Fill and drop | 0.623 / 0.622 | 0.965 / 0.978 | 1.127 / 1.095 | 0.667 / 0.666 |
| Reserve before fill | 0.602 / 0.612 | 0.978 / 0.990 | 1.100 / 1.094 | 0.684 / 0.689 |
| Grow after removing even keys | 0.921 / 0.924 | 0.988 / 1.012 | 0.922 / 0.943 | 0.682 / 0.691 |
| Shrink to fit after removals | 0.679 / 0.650 | 0.794 / 0.808 | 0.709 / 0.705 | 0.504 / 0.486 |
| Shrink to the original length after removals | 0.633 / 0.608 | 0.810 / 0.810 | 0.731 / 0.742 | 0.580 / 0.545 |
| Reserve zero after fill | 0.623 / 0.617 | 0.972 / 0.973 | 1.100 / 1.144 | 0.658 / 0.666 |
| Shrink to maximum word after fill | 0.623 / 0.619 | 0.961 / 0.994 | 1.146 / 1.114 | 0.665 / 0.662 |

At 65,536 entries, the owning-set shrink-to-fit lifetime took 4.91 and 4.87 ms in Vive versus 9.64 and 10.01 ms in Rust. The word-set fill/drop baseline took 1.23 and 1.20 ms against 1.09 ms. For owning maps, growth after creating holes was close in both layouts. [All 112 rows](results/resize-ratios.tsv) · [Stock implementation](clock.rs) · [Workload](lifecycle.vive.in)

The binaries from the qualified `47a38bd9` receiver matched all 16 issued controls. The 112-cell run accepted 896 of 1,211 pairs. Each arm calibrated its own repeat count. Run `python3 bench/hash-resize/replay.py` from `core/` to reconstruct every calibration, admission and paired timing row. [Protocol](results/resize-protocol.json) · [Qualification](results/qualification.json) · [Samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/hash-resize/results/resize-samples.jsonl.gz) · [Admissions](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/hash-resize/results/resize-groups.jsonl.gz)

The library also passed its original GCC and Clang histories and all lifetime and allocation controls on the public sparse-destructor guard. On that receiver, `eb8b24f0`, 12 of the 16 scored executables matched the measured `47a38bd9` files byte for byte. The four owning Vive executables changed. The whole-lifetime numbers above belong to the original cohort; this rebuild established functional behavior and executable identity, without retiming the changed inputs. [Receiver products](results/receiver-8ea.json)
