# Owning HashMap filter costs

The original Clang 18 study counts two Callgrind regions on the same complete
map. `xatu_map_filter_region` covers the filter operation. `vive_map_cost`
covers construction, filtering, draining and destruction. Each whole-root
profile also records the inclusive call edge into the filter. This edge agrees
with the independent filter-only profile.

```sh
./benchmarks/bench study hash-hash-map-retain-extract-mutate-and-early-close
./benchmarks/bench study hash-hash-map-retain-extract-mutate-and-early-close --full
./benchmarks/bench study hash-owning-map-filter-earlier-instructions --full
./benchmarks/bench study hash-hash-map-retain-extract-mutate-and-early-close --archive
```

The published table uses source `4a5ab8e661` and compiler `943f4c94ac`.
Revision `df4284ccb` published the measurements. The bounded default runs
six 4,096-entry inputs across word and owning key/value representations, both
reserve settings and all six policies. The full matrix crosses 4,096 and
65,536 entries, both representations, dense and four-times-reserved tables,
and keep, half extraction, complete extraction, take-first, edit-and-extract,
and close-unread. It runs 192 independent profiles, 432 complete native digest
controls and 72 Reference controls. The C++ subject is the original
`std::unordered_map` client. The Vive subject renames and outlines the one
reachable checked filter procedure identified by the original Lean source
resolver.

The earlier run used source `30a9c386ed` and compiler `cea48e724c`. Its
physical return records 48 cells and 192 profiles. The retained work log gives
four instruction values for two dense word inputs. The earlier selector
rebuilds this separate compiler and client. Its comparison uses those four
reported fields, and the captured original compiler exports identify its word
and owner programs.

Source builds require Linux x86-64, Lean 4.19, Clang/Clang++ 18 and Valgrind
with Callgrind. `--cache DIR` retains the compilers and native subjects.
`--artifacts DIR` retains the raw dumps, complete results and inclusive call
edges. The existing 24 native cases continue to measure complete map lifetimes.

## Keep-all controls

The public before and after revisions use their own compiler and map library
with the original input generator and Clang++ subject. Their keep-all
instruction counts agree with the historical programs on all eight
representation, reserve and size combinations. The marked clock uses eight
balanced pairs per cell in each of two orders, with 16 freshly constructed
65,536-entry maps per child. It checks the complete map result and verifies
that the marked function's object bytes survive timer insertion.

| Representation and reserve | Marked Vive/Clang++ Ir | Marked elapsed ratio, seed 82101 | Marked elapsed ratio, seed 38219 |
| --- | ---: | ---: | ---: |
| Word, dense | 3.000 | 1.570 | 1.548 |
| Word, four-times-reserved | 7.200 | 5.878 | 5.861 |
| Owner, dense | 3.667 | 0.603 | 0.604 |
| Owner, four-times-reserved | 7.166 | 1.987 | 1.970 |

At 65,536 entries, increasing the reserve adds 2,752,492 marked instructions
for words and 2,752,450 for owners. Seven instructions in the vacant-bucket
loop each retire 393,214 additional times for words and 393,208 for owners.
They test the occupancy byte, branch, advance and wrap the position, check the
backing bound, and repeat. The remaining address-level changes sum to minus
six in each case. The full map lifecycle uses fewer instructions than Clang++
on every original cell.

```sh
python3 -I -S benchmarks/studies/stdlib/map_filter_ir/current_keep.py --cache /tmp/map-filter-current --artifacts /tmp/map-filter-current/ir
python3 -I -S benchmarks/studies/stdlib/map_filter_ir/keep_clock.py --cache /tmp/map-filter-current --artifacts /tmp/map-filter-current/clock --cpu 90
python3 -I -S benchmarks/studies/stdlib/map_filter_ir/probe_slots.py --cache /tmp/map-filter-current --artifacts /tmp/map-filter-current/pc --current
```

Choose an available Linux CPU with an observable SMT sibling for the clock.
The raw measurements and linked-address comparisons accompany the source
qualification. [Numeric evidence](../../../results/2026-11-02-history/evidence/stdlib/map-filter-instructions.json.gz)

The measured vacant-bucket work in the owning keep-all filter is tracked in [issue #251](https://github.com/vive-code-lang/vive/issues/251).
