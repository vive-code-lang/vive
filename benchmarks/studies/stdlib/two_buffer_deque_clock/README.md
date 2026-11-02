# Both-end deque lifecycle clock

`./benchmarks/bench study stdlib-two-buffer-deque-clock` runs the historical two-buffer Core prototype, the contemporaneous Core ring, Rust `VecDeque` and C++ `std::deque`. Each timed call constructs the deque, inserts and removes the requested residents, folds the removed values into a digest and destroys the deque. The ordinary timing programs and the glibc-interposed allocator programs are separate products. [Source and ownership checks](../two_buffer_deque/README.md) · [Original timing producer](producer.py)

The bounded default runs 4,096 words with back pushes and alternating front/back removals, then 4,096 owners with alternating insertions and removals. It runs all four original providers once as a pilot and once in the original first timed block for each shape, with 16 complete lifecycles per child. It checks every process digest independently.

```sh
./benchmarks/bench study stdlib-two-buffer-deque-clock -- --cache "$CACHE"
./benchmarks/bench study stdlib-two-buffer-deque-clock -- --cache "$CACHE" --full
./benchmarks/bench study stdlib-two-buffer-deque-clock -- --regrade
```

Use Linux, Clang/Clang++ 18, Rust 1.95.0 and Core revision `941042fba`. The clock shares the source build and complete owner checks with the heap receiver. `--products` selects previously qualified programs, `--cpu` selects the physical CPU and `--sibling` records busy ticks on the parked sibling. `--artifacts` retains the per-process journal and stdout/stderr streams. `--out` writes JSON, or gzip-compressed JSON with a `.gz` suffix.

`--full` restores 24 cells across the two payload types, 4,096 and 65,536 residents, and the six insertion/removal schedules. It runs the 192 original pilot inputs and records the freshly calibrated repeat proposal. It then uses the original repeat counts and all 24 four-arm permutations per cell. Each of the 2,304 measured children has the original role, position, input and output. `--regrade` joins the 2,496 captured process outputs to the original plan, timing rows and per-cell paired summaries. [Original observations](history/cohort.json.gz)

On Xeon Platinum 8573C the warm bounded command took 0.188 and 0.192 seconds. The complete schedule took 586.91 seconds. All 2,496 fresh children returned their original digests, with zero busy ticks on the sibling throughout. Fresh calibration proposed different repeats for 11 of 24 cells. The timed comparison used the original counts in every cell. The eight timed executables were byte-identical to the historical programs. [Fresh process measurements](results/linux.json.gz)

With 65,536 words, back pushes followed by alternating removals cost the two-buffer prototype 2.774× the checked ring, 4.009× Rust and 2.320× C++. The archived medians were 2.730×, 3.953× and 2.330×. Alternating insertions and removals cost 1.912× the ring, 3.277× Rust and 2.011× C++ in the fresh cohort. For owners, the two fresh Rust ratios were 1.161× and 1.123×. These clocks measure the original proposed representation at its fixed issuer. The 1,008 allocation, capacity and ownership observations have a separate receiver. [Fresh paired ratios](results/linux.json.gz) · [Allocation observations](../two_buffer_deque/README.md)
