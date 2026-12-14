# First-attempt run compaction

A separate application author received the buffer contract and the Core language examples, with instructions to leave optimizer internals and prior benchmark results unread while writing the program. The first complete source compiled as a checked word-buffer export with exit code 0 and no diagnostics. The [first attempt preserved in draft 491](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/bench/optimizer/holdout/compact.vive) is the source used for measurement.

The first word declares how much of the payload to process. The program compacts adjacent equal words in stable order, then folds the compacted prefix backwards with wrapping arithmetic. Repeats separated by another value stay in the output. For example, `[6, 4, 4, 2, 4, 4, 8]` yields the compacted payload `[4, 2, 4, 8]` and digest `5026894`. A zero declared count returns zero. A missing header or a count beyond the physical payload takes the error edge without writing the caller's result.

The author compared the exported program with an independent group-by oracle on 6,825 inputs and nine named examples. The matched comparison adds unchanged-input and unchanged-error-result checks for each implementation. The Rust control uses `Vec::dedup` and the C++ control uses `std::unique`. Both make one private copy of the input, compact it, and read the compacted words backwards. [Independent ABI checks](check.py) · [Rust control](compact.rs) · [C++ control](compact.cpp)

To check the current compiler, run `./benchmarks/bench check 'compact-*'` from the repository root. The [current source](compact.vive) declares the public entry and its vacant slots directly. It reads and writes through `owner.load` and `owner.store`. The native case and the cursor-bounds checks use that same source.

## Measurements

Each entry is the median of 24 paired full-call timings. Ratios below 1 favor Vive. Every implementation receives the same generated input for its trial. The timer includes the private allocation, full copy, compaction, reverse digest and release. Input generation, startup and checking run outside the timer. Mixed runs have a mean length of four words and long runs have a mean length of 64.

| Payload words | Distribution | Vive µs | Vive / original Vive | Vive / Rust | Vive / C++ |
| ---: | --- | ---: | ---: | ---: | ---: |
| 4,096 | Unique | 7.67 | 0.946 | 1.211 | 1.030 |
| 4,096 | Mixed | 5.35 | 0.944 | 1.377 | 0.722 |
| 4,096 | Long | 3.93 | 0.960 | 1.851 | 1.230 |
| 131,072 | Unique | 312.46 | 0.962 | 1.121 | 1.016 |
| 131,072 | Mixed | 500.79 | 0.930 | 1.124 | 1.147 |
| 131,072 | Long | 218.91 | 0.918 | 1.276 | 1.137 |

Compiler `6360df0` took 4–8% less time than `7eaff40` on this first draft. Rust led on all six inputs. Vive was faster than C++ on the 4,096-word mixed input. The Rust control puts the private header at the end during the copy so it can truncate padding and call `Vec::dedup` without shifting the payload. The C++ control calls `std::unique` on the active prefix after copying the whole buffer. [Toolchains, sizes and paired IQRs](compact-linux.json) · [576 raw timings](compact-linux.tsv)

Run from `core/` on Linux. Set `BASE` and `CAND` to directories containing the two nativeC executables and their matching runtime directories, and `CPU` to an available logical CPU. Supply the actual revisions associated with those binaries; the values below identify the historical comparison. The runner builds baseline, candidate, Rust and C++ arms, checks their digests, pins itself to the selected CPU and writes results under `--out`. `--records` is optional; `--cycles` controls repetitions and defaults to six.

```sh
python3 bench/optimizer/holdout/run.py \
  --baseline "$BASE/nativeC" --baseline-runtime "$BASE/runtime" --baseline-revision 7eaff40 \
  --candidate "$CAND/nativeC" --candidate-runtime "$CAND/runtime" --candidate-revision 6360df0 \
  --cpu "$CPU" --out /tmp/vive-holdout --records /tmp/vive-holdout/records
```
