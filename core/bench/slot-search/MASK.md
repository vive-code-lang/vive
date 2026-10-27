# Grouped occupancy for hash-map traversal

`slots.mask dst cells start` reads up to 64 consecutive occupancy bytes. Bit zero describes `start`. Bits outside the capacity are zero, including when the entire window is beyond the end. The operation accepts owned or shared sparse storage, can reuse the starting-index slot for its result, and does not expose an element pointer. The executable model proves the value of each bit. Native code reads only the in-bounds prefix and reserves the exact runtime symbol `vv_slots_mask`. [Model and bit theorem](../../Vive/Values/IndexedBuffer.lean) · [Guard pages and exported source cases](mask_check.py)

The typed map iterator reads a group once and visits its set bits with a trailing-zero count. It obtains each resident through the ordinary checked slot borrow. The cursor carries three words, including the exact remaining count. The raw map cursor keeps its previous implementation. The compact hash set has its own occupancy representation and keeps its scalar traversal. [Map source](../../std/owned_hash_map.vive)

## Whole-lifecycle comparison

The candidate at `47f5fadf` ran in one six-arm executable with the prior `slots.find` map, both raw cursors, Rust 1.88 `HashMap`, and C++ `std::unordered_map`. Every sample inserts the same keys, removes three in four for the sparse layout, performs the requested number of complete passes, and drops the map. The 108 preflight cases agreed. The Rust and C++ hash controls agreed for all 65,536 workload keys and three boundary keys. The retained evidence distinguishes the measured source from its later integration.

The first run had 324 pilots and 1,296 full samples. Nine of the 18 cells contained at least one full sample below 180 ms. All six arms of those cells ran again in 12 balanced blocks with a longer calibration. All 648 confirmation samples lasted 353–769 ms. The table uses the complete confirmation for those cells and the original cohort for the other nine. A ratio compares elapsed time for two arms in the same block on CPU 34 with its sibling idle. [All paired ratios and cohort labels](results/mask/ratios.tsv) · [Sample counts and durations](results/mask/cohorts.json)

| Initial entries | Layout | Passes | Grouped / prior typed | Grouped / Rust | Grouped / C++ |
| ---: | --- | ---: | ---: | ---: | ---: |
| 64 | Dense | 1 | 1.030 | 0.615 | 0.233 |
| 64 | Dense | 16 | 1.010 | 1.395 | 0.824 |
| 64 | Sparse | 16 | 0.905 | 1.080 | 0.588 |
| 4,096 | Dense | 16 | 0.989 | 1.404 | 0.337 |
| 4,096 | Sparse | 16 | 0.790 | 1.278 | 0.536 |
| 65,536 | Dense | 16 | 0.452 | 1.239 | 0.281 |
| 65,536 | Sparse | 16 | 0.782 | 1.081 | 0.893 |

At 65,536 entries and 16 passes the two raw-cursor arms took 0.972 and 1.003 times as long in the dense and sparse layouts. They execute the same source cursor inside different generated units. Small timing differences include code placement and setup. Both large typed workloads improved over the prior iterator, and Rust remained faster in those two cells.
