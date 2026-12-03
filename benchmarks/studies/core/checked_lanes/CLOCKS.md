# Checked byte-sum and binary32 square-root clocks

Run the [clock driver](clock.py) from the repository root. Start with `--history` to inspect the saved observations, then choose a shape and a CPU for fresh timings. The [instruction study](README.md) describes the toolchain and captured inputs.

These Linux studies time the original resident native calls with a prepared 8,192-element input. The historical quartet contains the selected Vive issuer, an independent C++ control, Rust and a repeated Rust call. The square-root study uses the explicit eight-lane AVX C++ control from the original clock. The byte study uses the independently checked C++ addition. The frozen quartet substitutes post- and pre-unification Vive for the selected and repeat roles.

```sh
python3 benchmarks/studies/core/checked_lanes/clock.py core-ieee-map-clock
python3 benchmarks/studies/core/checked_lanes/clock.py core-checked-byte-clock --shipping --all-cases
python3 benchmarks/studies/core/checked_lanes/clock.py core-checked-byte-clock --case clang-middle --cpu 4 --full
python3 benchmarks/studies/core/checked_lanes/clock.py core-ieee-map-clock --history
```

The normal command runs four balanced positions for one Clang geometry. The bounded timer uses 512 complete map calls or 65,536 immediate refusals. The original clocks use 8,192 complete calls or 1,048,576 immediate refusals. `--all-cases` runs both host compilers and every scenario at the bounded extent. `--full` restores two copies of all 24 quartet orders in each selected cell. `--case` accepts `clang-finite` or `gcc-finite` for square root and host plus `full`, `middle` or `first` for the sum. `--report FILE` retains each attempted child's outcome and counters.

The timer checks the entire output before warmup and after the measured calls. The finite sqrt32 client also compares written length and MXCSR. For byte sums, the three original scenarios write exactly 8,192, 4,096 or zero bytes. The middle case refuses its input marker, and the first case refuses a value greater than 255.

Each child runs on one CPU with its SMT sibling parked. An admitted group requires the checked output, no voluntary switches, no busy sibling ticks and at least 99% thread CPU time relative to its measured elapsed interval in every arm. The full byte schedule also screens both CPUs before each batch of twelve groups. `--cpu N` chooses an available physical pair. `--seed N` changes the balanced order. `--history` regrades the complete original 404- and 1,856-child tapes, and separately reports the interrupted 1,008-child byte run. The original and fresh schedules can reject different numbers of attempted groups.

[Elapsed comparisons, witnesses and scope](../../../results/2026-11-02-history/evidence/research/core-checked-lane-clocks.md) · [Original instruction boundaries and source preparation](README.md)
