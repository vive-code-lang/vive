# Prepared hash-map instruction counts

These clients build the original map, start Callgrind at the marked operation and verify the entire returned frame. The projection clients observe both cursors when a key or value traversal forks. The pair client keeps both fields. The capacity, membership and edit clients use their original reserve hints, survivors, probes and owned values.

```sh
./benchmarks/bench study hash-occupancy-projection-instructions
./benchmarks/bench study hash-occupancy-capacity-instructions --list
./benchmarks/bench study hash-occupancy-projection-instructions --treatment libc-seek-profile --case keys-sparse257
./benchmarks/bench study hash-occupancy-pair-instructions --all --traces /tmp/hash-pair
callgrind_annotate /tmp/hash-pair/cNN.callgrind
```

The report identifies the trace for each measurement by its cell name. Use the reported cell in place of `cNN`. `--treatment` selects one original source experiment, `--case` matches a shape or role, and `--all` runs all source inputs for the selected operation. `--jobs 8` collects independent instruction counts concurrently. `--history-only` reads the recorded values. On the original Linux x86-64-v3 toolchain, `--expect-original` checks the count as well as the output. `--out FILE` retains the numeric report.

The five selectors retain 1,426 marked observations from 47 original experiment directories. They share 56 client programs, 46 provider sources, four marked drivers and 597 distinct source/input combinations. The capacity and projection experiments share 44 of those combinations. The prepared fixture and full returned frame determine equivalence along with the driver, provider and linked libraries. With compiled products cached on Xeon 8573C, the five defaults took 0.60–1.41 seconds each.

| Original marked operation | Saved counts | Source inputs within this operation |
| --- | ---: | ---: |
| Key and value projection | 1,052 | 324 |
| Capacity and occupancy scan | 264 | 264 |
| Insert, read and remove an owned value | 66 | 14 |
| Fixed-home membership | 17 | 12 |
| Pair traversal | 27 | 27 |

All 1,426 original counts matched the retained clients, the rebuilt clients and the public study commands on Xeon. The link recipe matters for a first libc call. With an extra unused libm dependency, 16 nonempty seek cells each executed 84 additional loader instructions. Of those, 41 were in `strcmp` and 43 in `do_lookup_x`. Binding symbols before the region made the tested key and value controls agree. Restoring each original ELF's declared dependencies reproduced all 16 original values under ordinary lazy binding.

A sparse key projection over the original 257-entry input took 16,539 guest instructions with the earlier cursor and 7,874 with grouped occupancy. The live-entry chain reduced the same projection to 3,934. Rust used 4,380 and Clang++ used 1,213. The prepared edit clock and live heap snapshot measure the additional work and storage in those representations. The shipping library's pair iterator has a separate target-specific comparison. [Prepared clocks and live storage](../hash_occupancy/README.md) · [Shipping pair iterator](../shared_iteration/RESULTS.md)

The public source bundle retains the original issuers, reachable libraries, checked entry programs, original C and C++ drivers, Rust providers and literal frames. It shares historical compiler preparation and controls with the prepared clock module. Use Linux, Valgrind 3.22, Clang 18 with GNU libstdc++, Rust 1.88 and Lean 4.19 for the historical counts. The original geometry and per-role totals are in `originals.json.gz`. [Qualification](qualification-linux.json) · [Raw observations and link diagnosis](../../../results/2026-11-02-history/evidence/stdlib/hash-projection-instructions.json.gz)

## The C78 projection checkpoint

The earlier release and C78 each ran 54 original key/value projection processes on the same nine map shapes. C78 used issuer and normal library `5e75d225` with the forwarded runtime at `574e2bf4`. Its six original linked clients differ from the earlier release. The four reissued checked C exports match the retained originals byte-for-byte, and all four compiled provider text sections match. Every original and freshly reissued result frame and marked instruction total agrees across all 54 inputs. Together with the earlier 1,426 marks, the five selectors expose 1,480 original observations. [Measured checkpoints](qualification-linux.json)

    ./benchmarks/bench study hash-occupancy-projection-instructions --treatment c78-occupancy-cost --all --expect-original
