# Indexed deque edits and resident range clocks

These five studies rebuild the checked and Rust programs that produced the original elapsed tables. The four edit drivers construct a deque, edit it, compute the complete returned word and release its residents inside the timed call. The range driver prepares the deque once, repeatedly calls `state_query` with the original held pivot, then releases it after the timer. Each child prints its accumulated 64-bit result and elapsed nanoseconds from `CLOCK_MONOTONIC`.

| Study | Original roles | Cells | Admitted groups | Physical children |
| --- | --- | ---: | ---: | ---: |
| `stdlib-deque-indexed-swap-clock` | Source swap, occupied-slot swap, Rust | 64 | 384 / 508 | 1,908 |
| `stdlib-deque-resident-range-clock` | Checked range, Rust `VecDeque::range` | 128 | 1,024 / 1,295 | 3,102 |
| `stdlib-deque-stable-removal-clock` | Checked indexed removal, Rust | 48 | 384 / 500 | 1,192 |
| `stdlib-deque-scalar-bulk-slide-clock` | Scalar shift, checked bulk slide, Rust | 96 | 576 / 929 | 3,363 |
| `stdlib-deque-matched-slide-helper-clock` | Matched public helper, checked bulk slide, Rust | 96 | 576 / 780 | 2,916 |

The original grids use words and owning elements at 4,096 and 65,536 residents, with both clock-first and kernel-first links. Swap has eight modes, range has sixteen, stable removal has six, and each slide study has twelve. Each candidate group runs the original arm order on one physical CPU. The source operator admits a group when every child has at least 0.98 CPU/wall and its sibling records zero busy ticks. The tables include the two calibration children per arm and every refused attempt. Setup, process wall time, admission and the operation timer are separate observations.

```sh
./benchmarks/bench study stdlib-deque-resident-range-clock -- --cpu 2 --artifacts /tmp/range-quick
./benchmarks/bench study stdlib-deque-resident-range-clock -- --history-only --artifacts /tmp/range-original-tape
./benchmarks/bench study stdlib-deque-resident-range-clock -- --profile original --cpu 2 --artifacts /tmp/range-reissue
./benchmarks/bench study stdlib-deque-resident-range-clock -- --comparison shipping --profile all --cpu 2 --artifacts /tmp/range-shipping
```

Choose a Linux CPU with an online idle sibling and a new output directory. The ordinary default measures two original cells at a 35 ms target, a clock-first word and a kernel-first owner in different original modes. `--profile all` measures every cell at that target. `--profile original` restores the complete grid and 175 ms calibration target. `--history-only` regrades the original PID/argv, value, elapsed time and each group decision against the independent source model. `--check-only` runs every source mode on 0, 1, 8 and 64 residents. `cell-timings.tsv` reports admitted per-arm medians and the quartiles of paired elapsed ratios. The original child records retain full process and sibling observations.

The historical recipes use Lean 4.19.0, Clang 18, Rust 1.88.0 and x86-64-v3. `prepare.py SCOPE --sources-only` restores the required inputs from public Git bases and scoped patches. `--issuer NAME=CORE` reuses an existing compatible built SDK. The frozen comparison issues the ordinary swap, stable removal, scalar slide or matched public-helper workload through b5df8260c and c6014b6e7. Both frozen compilers refuse the original experimental `slots.swap` and `slots.slide` instructions. Those alternatives run under their matching historical issuers. It also links the original Rust source and the suite's Clang++20 `std::deque` controls to the same clock. The resident Clang++ fixture calls the existing range comparator with the historical held pivot. The checked range fixture adapts its scalar arguments to each issuer's actual private C ABI.

The child tapes and source recipes are in [inputs](inputs/). The original tapes contain 432 cells, 2,944 admitted groups and 12,481 physical children. Regrading them reproduces all 944 reported ratio rows and all 4,720 displayed durations and quartiles. The original host retains the source operators and inputs. All 52 original executable paths had retired when the actors were rebuilt. The fresh Linux receiver uses the reconstructed programs and records its own physical children. The native `deque-swap-*`, `deque-range-*` and `deque-index-shifts-*` cases and the allocator/marked-call studies keep their own timing boundaries.

The Linux reissue admitted all 2,944 required original-role groups from 9,961 fresh children. Its separate frozen four-arm comparison admitted 3,456 groups from 18,088 children. For 64 middle removals from 4,096 words, the historical matched library took 11.65× and 10.71× Rust's time in the two link orders. The historical bulk slide took 0.96× and 0.94×. Frozen post-unification Core took 10.98× in each placement through the supported library. Both frozen issuers refused the experimental `slots.slide` instruction. The earlier contested slide and helper runs are archived separately from the clean full reissues. [Per-cell clocks and source grades](qualification-linux.json.gz) · [Indexed deque shifts, #101](https://github.com/vive-code-lang/vive/issues/101)
