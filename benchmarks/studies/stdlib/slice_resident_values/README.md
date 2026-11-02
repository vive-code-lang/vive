# Resident-value slice chunks and windows

This study traverses a prepared slice of 4,096 or 65,536 residents. Each returned range contributes its length and the ordering of its first and last values relative to a separate sentinel. Word residents and independently allocated two-word owners have separate programs. The common C driver times only the query. Fixture construction, destruction and digest checking occur outside that interval.

Each checked program has two Rust controls. One dispatch uses literal widths at each iterator call site. The other chooses a width at runtime from the same mode input as Vive. The original selected eight modes cover a whole slice, windows of one and three, forward chunks of one and three, alternating reverse chunks, exact chunks with a remainder, and an oversized window. Each role runs with the driver linked first and with the kernel linked first.

```sh
./benchmarks/bench study stdlib-slice-resident-values --history
./benchmarks/bench study stdlib-slice-resident-values --stage-only --cache /tmp/slice-resident
./benchmarks/bench study stdlib-slice-resident-values --cache /tmp/slice-resident
./benchmarks/bench study stdlib-slice-resident-values --cache /tmp/slice-resident --all-cells
./benchmarks/bench study stdlib-slice-resident-values --cache /tmp/slice-resident --full
```

A cold Linux build needs Lean 4.19, Clang 18 and Rust 1.88. Supply tool paths with `--lake`, `--cc` and `--rustc`. The default times six cells at a 12 ms calibration target. `--all-cells` times all 64 at 30 ms. `--full` runs the original 175 ms target, six balanced arm orders and seed 808733. Each accepted triple requires at least 98% child CPU/wall and zero busy sibling ticks on all three members. Use `--cpu` for the selected physical core and `--out` for a new raw output directory. `--build-only --valgrind` repeats the original 48 leak and mutation checks.

Source staging applies the two original Git changes to public `37f3d106` and recovers commits `83def1c1` and `281c8052` with their original trees. The 170 native compiler, frontend, runtime and build inputs used here match the public Draft 42 issuer `aa6021b9` and its selected `b502f684` checkout. The functional harness grades the unchanged and mutated first resident under both Rust dispatches. It also runs the original checked Reference queries, normal linked subjects and allocation audits. [Source inventory](sources.json)

The historical 64 cells admitted 384 of 518 triples over 1,938 child records, including 384 calibration pilots. All 192 paired ratio rows and the 32 cross-placement decisions reproduce from those records. The first startup used a hyphenated role label, failed before launching a pilot and was retried with the measured underscore labels. Its separate wrapper record accounts for the 1,945th terminal process ID. [Original samples, admissions and startup](history.json.gz)

For 65,536 word residents, checked width-one windows took 1.274× and 1.275× the literal-width Rust time across the two placements, and 0.761× and 0.700× the runtime-width Rust time. Width-one chunks took 2.001× and 1.989× the literal-width Rust time and 1.192× and 1.189× the runtime-width time. These figures use the original paired medians. The earlier `2276952c` study compared the two endpoints with each other. Its width-one result can be determined from the shape alone.

The source-built Linux replay passed 3,564 functional calls and 48 Valgrind invocations. The six-cell default admitted all 36 triples in 144 children. At 30 ms all 64 cells admitted 384 of 388 triples in 1,548 children. At the original 175 ms target they admitted 384 of 389 in 1,551 children. Every admitted child had zero busy sibling ticks. The full replay measured checked width-one windows over 65,536 words at 1.274× and 1.270× literal-width Rust, and 0.762× and 0.699× runtime-width Rust, with the clock linked first and second respectively. The first bounded replay exposed an oracle argument mismatch before it produced any samples. The corrected three windows are recorded separately. [Qualification](qualification.json) · [Child samples, admissions and paired results](samples.json.gz)
