# Checker, collection and Rust consumer qualification

Measurements use the November 6 main baseline `8563c838c`. The slot-mask treatment is `658faa2be`, the B-tree change is `780aa4d05`, and the proof split is `5f9fe9f3f`.

## Recording occupied frame slots

Linux Xeon 8573C, Lean 4.19.0, Callgrind 3.22. Counts measure the compiler. Each cell gives dynamic instructions.

| Export | Occupancy before | Occupancy after | Complete export before | Complete export after |
| --- | ---: | ---: | ---: | ---: |
| Owning set | 5,850,381 | 4,309,851 | 285,430,117 | 283,970,704 |
| PNG header | 9,191,953 | 6,497,853 | 312,933,981 | 310,299,416 |

All 22 original compiler outputs matched byte-for-byte. Before/after per-instruction occupancy agreed for frame widths 1, 8, 32, 63, 64, 65, 97 and 128. The masks also agreed with independent expected values as each slot became live and then vacant, including bit 63. Across five randomized paired schedules of all 22 cases per seed, median complete-schedule elapsed ratios were 1.003 and 0.999. The isolated instruction savings did not produce a repeatable elapsed gain across the full schedule. [Original inputs and cases](../../studies/core/range_planning/README.md)

## Releasing exhausted B-tree iterators

Append now releases the left iterator and recovers the empty right storage before rebuilding the destination index. On M5 Max the maintained append receiver passed 560 Rust map/set outcomes, 3,120 allocation and custody rows, 54 reference observations and the duplicate-place and mandatory-owner refusals. Its C clients used ASan and UBSan. A separate paired replay compared 71 focused append histories with the original library, including 25 refusals. All returned statuses, digests, allocation counts and ordered owner-release traces matched. [Append receiver](../../../core/bench/btree-order/check_append.py)

## Proof-only changes

The three ownership theorems retain their names and statements in `Check.Effects`. An edit adding a Lean proof to that module, and the subsequent restoration, each rebuilt the proof module when requested. Both `lake build nativeC` runs reused every target. The complete Core build and audit passed with 9,906 public theorem declarations. All 22 original compiler outputs and seven additionally compiled Clang objects matched the baseline. [Proof module](../../../core/Vive/Core/Check/Effects.lean)

## Rust default-stack compilation on Linux

The original 222-slot Core program and archived observer reproduced SIGSEGV under Linux x86-64 rustc 1.87.0 with the default compiler stack. The same historical Rust source compiled with an explicit 16 MiB compiler stack. Rust 1.99.1 compiled it under both settings. Through the maintained C backend, the generated Rust interface's maximum textual delimiter nesting fell from 1,080 to 4.

On each Rust version, the default stack passed all 480 archived native observations from 40 issued units, both call styles, O0 and O2. Clang used the corresponding optimization level. The original observers checked returned values, refusals, input preservation and allocation events. The first inline scalar O0 compilation took 134 ms in rustc and 42 ms in Clang on 1.87, with peak RSS of 122,112 and 96,000 KiB respectively. On 1.99 the corresponding times were 87 and 41 ms and peak RSS was 127,488 and 96,768 KiB. These are separate compile processes and single resource observations. [Original failure and receipt](../../../docs/research/generated-control-depth.md)

The `core-followup-checks` evidence group includes the counter profiles, compiled-interface inputs, allocation histories and individual compiler observations. Restore it with `python3 scripts/artifacts.py restore core-followup-checks --from release`.

The [PostgreSQL HAVING replay](postgres.md) measures the current binding, the historical scanner and the real grouped SQL request on the same Xeon.

The [worker-emission file split](worker-emission.md) compares incremental compile times separately for unit assembly and per-function edits.

The [DocID and PNG Paeth replay](native-rows.md) compares the frozen and current native rows on two CPUs and measures Paeth separately in the registered decoder.

The [Regolith storage-key replay](regolith-storage-keys.md) compares the maintained Rust binding with both retired issuers and measures the call boundary on the original short keys.

The [Sobel and square-root replay](sobel.md) isolates multiview bounds savings, checks shortened outputs and compares the native target profiles against the original floating-point and CPU-mask observations.

[Native text timings across link placements](text-placement.md) regrades the original bounds-check controls and measures a complete mixed UTF-8 request at sixteen known addresses.

[Embedded-source rebuilds](embedded-build.md) compares the invalidated Lean modules, warm build times and exported C after editing a single scanner input.
