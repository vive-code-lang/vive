# Specialized frame scanner

`core-specialized-frame-scanner` builds the original Lean `scanC` emitter. Its generated C carries a pointer and remaining byte count. The three controls are the retained index-based C, C++20 `std::span` and Rust slices. All use the original separately compiled repeat callers. The ordinary Core frame cases use a different source and compiler. [Original scanner results](../../../../core/bench/scanner/RESULTS.md).

On Linux x86-64, run the normal selector for a bounded replay. A cold cache builds the historical Lean target and links eight libraries. A warm run takes about 0.23 seconds on the measured Xeon. It checks the eight libraries against 1,627 edge inputs and all 131 timed packets, then runs one block for each of the 17 original case/layout groups with a target of 65,536 visited headers per arm. GNU `nm`, `size` and the actual stripped files supply the physical measurements.

```sh
./benchmarks/bench study core-specialized-frame-scanner
./benchmarks/bench study core-specialized-frame-scanner -- --full --cpu 92 --output /tmp/scanner.json
```

The complete schedule has three cohorts. The initial index clock uses 90 blocks and three arms. The placement clock uses 144 blocks and four arms at offsets `0x1050` and `0x1000`. The final clock executes the original four-arm measurement loop for 192 blocks, including 128 mixed packets. Each complete run returns 1,614 elapsed observations and checks the wrapped result sum for every measured call. Use `--cohort index`, `--cohort placement` or `--cohort timings` to run one cohort.

The initial table records its repetitions and arm order. Its caller-first layout follows the original report. The placement table records the order, case, layout and elapsed times. It omits the repetitions and warmup count. For those 144 blocks, the replay uses the neighboring original operator's 4,194,304-header target and eight warmup calls. The final operator supplies its own original counts and ordering. [Index table](../../../../core/bench/scanner/evidence/index.tsv) · [Placement table](../../../../core/bench/scanner/evidence/placement.tsv) · [Final table](../../../../core/bench/scanner/evidence/timings.tsv).

The qualification used Lean 4.19.0, Clang and Clang++ 18.1.3, Rust 1.95.0 and GNU binutils 2.42 on a Xeon Platinum 8573C. Use `--lake`, `--cc`, `--cxx` and `--rustc` to select installed tools. The raw reports retain the actual versions. Use `--rebuild` to replace a cached build and `--fixtures DIR` to save the complete packet bytes.

Both fresh full runs reproduced the short-input index penalty at the caller-first layout. Index/C++ measured 1.232× and 1.235× in the final cohort, versus 1.002× and 1.001× for rolling/C++. Swapping the same objects moved the index scanner from `0x1050` to `0x1000` and the repeat caller from `0x1000` to `0x1040`. The index/C++ ratios fell to 1.064× and 1.018×. The selected rolling scanner had no repeatable slowdown above 5% against C++ or Rust in the eight final groups. [Qualification and raw reports](qualification.json).
