# Hash-table and deque lifetimes

These five studies start a native process that repeatedly constructs a collection, performs the recorded operations and destroys it. Each child returns the checksum of all repetitions and the elapsed nanoseconds inside its native driver. The sampler records process CPU/wall, actual affinity, hardware-sibling busy ticks and complete stdout. Ratios pair programs in the same admitted group and divide each elapsed time by its own repeat count.

| Selector | Measured operation | Original complete schedule |
| --- | --- | --- |
| `stdlib-hash-capacity-clock` | Fill, clear, refill, sparse refill and empty reserved maps and sets | 80 cells, 640 admitted pairs |
| `stdlib-hash-empty-guard-clock` | Original and guarded C emitters with the same source and Rust control | 80 cells, 480 admitted triples |
| `stdlib-hash-resize-clock` | Reserve, erase alternating keys, shrink, shrink to fit and no-op requests | 112 cells, 896 admitted pairs |
| `stdlib-hash-drain-clock` | Visit all, half or sixteen entries, discard a remainder, refill holes or drain an empty table | 112 cells, 896 admitted pairs |
| `stdlib-deque-drain-direct-close` | Finish a wrapped range through the cursor or close it directly, with Rust VecDeque as the third program | 32 cells, 192 admitted triples |

Run a bounded study on x86-64-v3 Linux with Clang, Clang++, Rust 1.88 and Lean 4.19. Select a logical CPU whose SMT sibling can stay idle. When you omit `--cpu`, the runner samples sibling activity and selects a quiet available pair. The two bounded input cells use real 4,096- and 65,536-entry clients in the two original link placements.

```sh
./benchmarks/bench study stdlib-hash-drain-clock -- --cpu 8
./benchmarks/bench study stdlib-hash-drain-clock -- --cpu 8 --comparison frozen --artifacts /tmp/drain-frozen
./benchmarks/bench study stdlib-hash-drain-clock -- --list-cases
./benchmarks/bench study stdlib-hash-drain-clock -- --cpu 8 --comparison frozen --case map_word/65536/3/clock-first --instructions --artifacts /tmp/drain-ir
./benchmarks/bench study stdlib-hash-drain-clock -- --cpu 8 --full --artifacts /tmp/drain-original-schedule
./benchmarks/bench study stdlib-hash-drain-clock -- --list-cases
./benchmarks/bench study stdlib-hash-drain-clock -- --cpu 8 --case map_word/4096/3/clock-first
./benchmarks/bench study stdlib-hash-drain-clock -- --history
```

The default selects the original source treatments and Rust. The empty-guard study changes the original C emitter to skip an occupancy scan when a sparse slot store has no live elements. Its collection source and Rust actor are identical to the capacity study. `--comparison frozen` issues the same measured policy through pre-unification `b5df8260c` and post-unification `c6014b6e7` with independent Clang++ standard-library and Rust programs. The deque compiler comparison uses the direct-close policy. The C++ word capacity loop comes from the original region control. The owning controls allocate two words per payload, including the lookup owner used for set removals. C++ unordered containers and deque retain their standard node, bucket and segment layouts. A semantic check compares their complete results in both link placements and records their allocation observers separately.

The default targets 60 ms per arm. `--full` restores all original input cells, layouts, order rotations, seed and the original 175 ms target. Calibration performs two physical pilots per arm. An admitted group requires a zero busy-sibling delta and child CPU/wall of at least 0.98 for every participant. Rejected groups remain in the raw tape. The 12 ms exploratory target required frequent retries because startup and scheduling consumed much of the admission margin.

Use `--prepare-only` to issue and check the selected clients before timing. `--stage-only` restores their scoped source trees without building a compiler. `--repo` accepts an ordinary public Git clone and `--cache` selects the source, compiler and program cache. `--issuer ROLE=CORE` reuses an already built matching compiler with its runtime. The historical roles are `issuer-storage`, `issuer-empty`, `issuer-resize` and `issuer-drain`. The latter also issues the deque programs. With `--comparison release`, the same historical client imports each compiler release’s own standard library. The C++ and Rust programs are shared with the frozen comparison. The frozen roles are `before` and `after`. Each client records its original source revision, issuer revision and public Git base.

The original capacity attempt calibrated both arms with one repeat count. In four 4K empty-set cells the checked child took 19–22 seconds and none of their pairs passed. The run stopped with 534 accepted groups and 39 complete cells. Its successor calibrated each arm separately and completed all 80 cells. A later transfer contained the same 869,651-byte child tape. The first empty-guard reservation overlapped another timed job. Of its 229 attempts, 153 met the technical filter and none counted toward a score. The subsequent dedicated reservation completed all 480 groups. `--history` checks every recorded PID, invocation, return, checksum, elapsed value and group admission. It preserves the incomplete and unscored decisions.

With `--instructions`, Callgrind marks the public export in the linked native program and counts one complete lifetime by default. Pass `--calls 64` to amortize the first allocation and runtime symbol lookup. The trace and its command are saved beside the checked checksum. Use `--heap` to relink the same object with the existing glibc allocation observer and count requested bytes, peak live bytes and releases. The timed binaries do not contain that observer. Use a separate artifact directory for each cohort.


| Input mode | Operations in order |
| --- | --- |
| Capacity or empty guard, 0–4 | Fill and drop, fill and clear, clear and refill, clear and refill at one sixteenth capacity, clear an empty reservation |
| Resize, 0–6 | Fill a reservation, reserve from empty, grow after deleting alternating keys, shrink those survivors to fit, shrink to a requested floor, reserve zero, request the maximum shrink floor |
| Hash drain, 0–6 | Filled control, close unread, read all, read 16, read half, drain holes and refill, drain an empty reservation |
| Deque drain, 0/1/5/6 | Filled control, read the whole range, read 16 from the middle half then close, close the middle half unread |

[Measured Xeon lifetimes, compiler comparisons and baseline gaps](RESULTS.md).
