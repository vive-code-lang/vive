# BinaryHeap lifecycle clocks

These six Linux studies time a complete call that constructs a heap, performs the selected operations, and destroys its remaining storage. The clock reports monotonic nanoseconds per call. A separate linked allocation driver checks the result, backing allocations, reallocations, frees and 16-byte owned payloads before timing.

| Study | Original checked source | Original comparison | Geometries | Admitted / offered groups |
| --- | --- | --- | ---: | ---: |
| `stdlib-heap-storage-rust-clock` | `8bca0b2c`, reissued from `fa949290b` | Checked and Rust, eight storage lifecycles | 64 | 512 / 609 |
| `stdlib-heap-storage-three-arm-clock` | `261612e0a` | Checked, Rust and Clang++ on the same lifecycles | 64 | 384 / 462 |
| `stdlib-heap-increasing-path-clock` | `261612e0a` and `4a03735b8` | Resident swaps and two-pass insertion, ascending keys | 8 | 64 / 69 |
| `stdlib-heap-diverse-path-clock` | Same two checked sources | Both insertions, Clang++ and Rust, descending, mixed and repeated keys | 24 | 192 / 204 |
| `stdlib-heap-drain-clock` | `9dbdb6a5f`, reissued from `efc16513d` | Checked and Rust, eight drain lifecycles | 64 | 512 / 568 |
| `stdlib-heap-resident-compiler-clock` | `f52f31c7b` under `75888df90` and `d54d03436` | The ordinary compiler and its closed resident-transfer treatment, four key shapes | 32 | 256 / 277 |

The storage and drain grids use 4,096 and 65,536 words or owned two-word arrays. The shape and compiler grids use 65,536 elements and measure build/pop or build/clear. Every original grid includes both clock-first and kernel-first object link orders. Storage covers incremental construction, shared scans, clear/refill, half-capacity reserve or reserve-exact, zero-additional reserve and an empty scan followed by refill. Drain covers construction/drop, both ends, alternating ends, dropping all or part of a drain, and reusing the original backing.

Run a selector through the ordinary catalog.

```sh
./benchmarks/bench study stdlib-heap-diverse-path-clock --cpu 2 --out /tmp/heap-diverse.json
```

A prepared run needs the pinned Linux Clang 18 and Rust 1.88.0 tools. Cold preparation also needs a Git checkout containing the public source revisions and Lean 4.19.0. Select an available logical CPU and leave its sibling idle. Supply existing compiler trees with `--storage-core`, `--drain-core`, `--before-core` and `--after-core`, or let the receiver prepare them under `--cache`. Use `--prepare-only --full` to build both link orders and every original key shape.

The default clocks two original geometries at a 32-ms per-child target. It compares the original roles, then independently compares `b5df8260c`, `c6014b6e7`, Clang++ and Rust on the same source and input. The two insertion studies repeat that four-arm comparison for each checked heap body. The resident compiler study holds the ordinary heap source fixed while its original compiler pair changes. The historical Clang++ storage control uses its actual standard vector and heap algorithms. The fresh drain comparison adds an independently implemented C++ control. For the two half-capacity storage modes, Clang++ allocates a second backing while the checked and Rust programs reallocate once. The allocation witness preserves that difference.

- `--full` runs the bounded paired clock over every original geometry with the same historical and frozen compiler cohorts.
- `--original` runs only the original roles with their source operator, original geometry, link orders and balanced schedule. It restores the 45-ms pilot, the 135-ms shape, 165-ms resident compiler or 175-ms lifecycle target and the recorded seed. Both clocks require zero busy sibling ticks and at least 98% process CPU/wall for every child in an admitted group.
- `--history` regrades the 6,496 retained historical child records across the six studies. It checks the complete digest, elapsed field, child/order bindings and admission decision. No compiler or Linux timer is needed to read those records. The original executable argument is stored as its basename.

The [Linux qualification](qualification-linux.json.gz) contains both bounded seeds, the full original source schedule and the complete bounded frozen/control grid for all six studies. All 100 reopened scored kernel symbols matched their rebuilt counterparts byte for byte, including all 32 complete ELF files from the resident compiler study. The source-host records bind the first storage and drain products to their public reissues. The storage compiler's checked inputs at `0b4ce571c` match public `452c50e8e`. Drain uses `aa6021b9c`. The recovered `4a03735b8` commit changes only `core/std/binary_heap.vive` relative to `261612e0a`. Its tracked patch restores the exact two-pass body. The `d54d03436` compiler treatment adds the closed resident path in two Lean files. It was measured independently of the two-pass library edit. Both original compilers and their 32 linked programs were recovered. The frozen after compiler uses its implicit storage import for the original procedure graph.

The original 65,536-word ascending build/clear clock took about 2.2 times Rust and Clang++ on the clock-first layout. The two-pass body scans ancestors and then moves displaced residents down that path. Its elapsed result varies with key order and payload. Under the separate compiler treatment, ascending word build/clear took 0.822 and 0.816 times the original compiler across the two link orders. Mixed owned build/clear took 1.025 and 1.019 times the original. The complete results are in the paired tapes. The distinct marked iterator/clear and 256-element native callers remain in their own studies. [Queue and vector investigation](https://github.com/vive-code-lang/vive/issues/105)
