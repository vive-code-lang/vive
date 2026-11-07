# Standard library composition on M5 and Xeon

The combined source adds allocation-free empty hash collections, 18 checked text operations and a shared adjacent-vector predicate with explicit duplicate settlement. It landed in paired contract 115. The original three library revisions and their source-only composition are recoverable from the archived Git bundle. All six bundle prerequisites are ancestors of the published merge. [Shared merge](https://github.com/vive-code-lang/vive/commit/ea982a2e3d12e01167d235bbc02a45aa59876984) · [Original handoff](https://github.com/vive-code-lang/vive/issues/7)

## Behavior and ownership

| Area | Executed checks |
| --- | --- |
| Hash collections | Zero-reserve map and set capacity sum to zero, including with the first allocation denied. On the earlier source those capacities summed to 10, and denying the first allocation refused construction. The first-insertion replay covers 360 owner schedules. The borrowed-collision replay covers 1,722 histories and 35 Reference cases. Four packed lookup/removal paths each pass 1,180 native schedules, with 252 Reference cases across the paths. |
| Checked text | Rust 1.88, Release and fatal ASan/UBSan cover all 1,112,064 Unicode scalars, all 65,536 UTF-16 units and all 65,536 pairs of bytes for ASCII comparison. Indexed edits cover 24,347 ordinary and 6,250 allocation-denial histories. Reference replays all 7,857 indexed inserts, removals and range deletions. |
| Shared vector predicates | 930 Rust histories, 12,333 schedules in each native profile, 59 Reference frames and six admission refusals. The mutable and public cursor forms also pass their existing 2,096 Rust histories and 2,412 native schedules apiece. |
| Paired boundary | 245 conformance fixtures, 23 numeric oracle inputs, 58 native storage programs and four Rust-host inputs passed on M5. The clean Xeon Core build and formal audit checked 9,956 theorem declarations with `propext`, `Quot.sound` and `Classical.choice`. |

At the vector module entry, the ordinary declarations query preserves all 33 earlier procedure records and five nominal records, including private nominal markers. It adds `same_vector_neighbors` and `vector_dedup_by_ref`. The shared policy uses the existing `settle_vector_dedup_value` binding. Base and candidate use the same declarations executable. [Vector operations](../../../core/bench/vector-dedup-by/README.md)

The cursor selector carries a vacancy across a call whose actuals exclude that cursor. It also uses the existing operand-disjointness proof for primitives without a write summary. On both exits the tracked slot retains the same reference-machine value. All six sampled text translations and their M5 objects were byte-identical before and after the proof change. [Selector](../../../core/Vive/Core/Optimize/Compaction/Vacancy.lean) · [Reference proof](../../../core/Vive/Core/CursorVacancy.lean)

## Runtime

Hash rows measure the complete owning collection lifecycle in nanoseconds. The prior version allocates initial backing. Vector rows measure adjacent deduplication over 65,536 words in microseconds. The prior version is the historical shared-predicate source compiled by the same current compiler. Vector input refill and verification occur outside the timed call. C++ calls `std::unique` and Rust calls `Vec::dedup_by` with the same low-byte predicate. Rust owns its vector allocation. Each arm must return the expected callback count and full survivor sequence.

| CPU | Workload | Unit | Vive | Prior | Clang C++ | Rust | Vive/prior |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| M5 Max | Map, empty | ns | 15.8 | 31.5 | 16.7 | 15.9 | 0.501 |
| M5 Max | Map, singleton | ns | 127.3 | 125.0 | 146.9 | 140.0 | 1.021 |
| M5 Max | Map, grow | ns | 12,005.0 | 11,427.2 | 14,514.9 | 10,956.3 | 1.043 |
| M5 Max | Set, empty | ns | 18.9 | 49.3 | 16.5 | 16.0 | 0.384 |
| M5 Max | Set, singleton | ns | 127.3 | 129.6 | 123.0 | 106.3 | 0.982 |
| M5 Max | Set, grow | ns | 7,885.1 | 7,758.7 | 12,263.3 | 8,465.0 | 1.007 |
| M5 Max | Vector, distinct | µs | 11.46 | 11.04 | 15.76 | 14.94 | 1.034 |
| M5 Max | Vector, groups of four | µs | 14.40 | 17.81 | 15.55 | 21.42 | 0.808 |
| M5 Max | Vector, mixed run lengths | µs | 14.47 | 19.20 | 15.74 | 15.94 | 0.733 |
| Xeon 8573C | Map, empty | ns | 16.2 | 24.5 | 20.5 | 14.0 | 0.659 |
| Xeon 8573C | Map, singleton | ns | 97.7 | 95.3 | 171.9 | 123.0 | 1.047 |
| Xeon 8573C | Map, grow | ns | 14,511.5 | 14,399.5 | 18,542.8 | 15,957.3 | 1.007 |
| Xeon 8573C | Set, empty | ns | 23.1 | 42.9 | 20.8 | 14.7 | 0.538 |
| Xeon 8573C | Set, singleton | ns | 112.4 | 103.5 | 142.7 | 100.9 | 1.085 |
| Xeon 8573C | Set, grow | ns | 9,744.0 | 9,575.2 | 14,775.3 | 11,321.5 | 1.015 |
| Xeon 8573C | Vector, distinct | µs | 22.16 | 22.05 | 25.74 | 22.65 | 1.006 |
| Xeon 8573C | Vector, groups of four | µs | 29.29 | 41.10 | 54.78 | 27.52 | 0.713 |
| Xeon 8573C | Vector, mixed run lengths | µs | 31.89 | 41.35 | 60.22 | 27.05 | 0.767 |

The table shows median runtime and the median within-block ratio. Hash rows use 40 paired blocks across two counterordered seeds. Vector rows use 64 paired blocks across two seeds. The raw vector study also includes 512 and 8,192 elements, equal and late-duplicate inputs, and run lengths two, three, five and seven. M5 used Apple Clang. Xeon used Clang 18.1.3 at x86-64-v3. Both Rust controls used 1.88.0.

Empty lifecycles improved on both CPUs. The Xeon singleton set cost 8.8% and 8.3% more in the two seeds. On M5 the first set runs cost 12.5% and 10.6% more, while a fresh build gave ratios of 0.962 and 0.994. Placing both builds in the same randomized study produced ratios of 1.005 and 1.028 for the first pair and 1.015 and 0.997 for the second pair. The generated C for both implementations matched across these M5 runs. The small M5 effect has no stable direction.

A single shared compaction loop passed the owner controls but took about 25% longer on the M5 groups-of-four input. The integrated source carries a borrowed survivor between comparisons. On M5 its grouped ratio was 1.000 in the three-arm study and 0.808 with the Rust arm included. On Xeon the corresponding ratios were 0.791 and 0.713. The measurements support retaining the paired traversal. Its exact speedup depends on the timed build and study.

## Replay

Run the named `hash-map-owned-{empty,singleton,grow}` and `hash-set-owned-{empty,singleton,grow}` cases through `./benchmarks/bench check` and `./benchmarks/bench run`. The archive retains all paired samples, the actual eager C inputs, the vector driver and Rust control, and the four M5 singleton-set subject libraries. The qualification scripts and direct commands are in the owning modules. [Hash controls](../../../core/bench/hash-storage/README.md) · [Text controls](../../../core/std/coverage/TEXT.md) · [Shared vector controls](../../../core/bench/vector-dedup-by/README.md)

Run `python3 -E scripts/artifacts.py restore core-stdlib-composition --from release` from the repository root. The raw bundles appear in this directory under `raw/`. A fresh standard restore reproduced all 15 files and all 8,344,802 selected bytes. Unbundling the original Git composition recovered tree `515421725385feae44e0b7afef80afc10cc7c806`. `revisions.json` identifies the source, compiled issuer, paired spec and final fixture revisions. `historical-composition.tar.gz` includes the original Git bundle and study selections. `git bundle verify original.bundle` checks its prerequisites. The Xeon suite marked its partial source export dirty. The exported Core and benchmark trees matched Git, and all four candidate/eager hash translations were independently regenerated and matched byte-for-byte on both machines. [Private release asset](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/core-stdlib-composition-20261107.tar.gz)
