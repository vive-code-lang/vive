# Elapsed time for two checked range reversals

`stdlib-disjoint-range-reversal-clock` measures the original two-reversal workload. Every call constructs 65,536 words, starts its clock, visits two mutable ranges repeatedly, stops its clock, folds the complete root and destroys it. The reported nanoseconds cover the visits between the marks. Each iteration obtains a 0/1 offset from the same external function in both programs. Rust calls `get_disjoint_mut` and reverses both admitted children. The checked program uses the ordinary disjoint-range callback and the original nested split for the nested case. [Checked source used by the original caller](https://github.com/vive-code-lang/vive/blob/101951c72126506ac21ad1ae4f05c90d615542c8/core/bench/slice-disjoint/measure.vive) · [Timed checked caller](workload.vive) · [Independent Rust caller](stock.rs)

| Operation | Base ranges before the alternating offset | Iterations per marked batch |
|---|---|---:|
| Gapped eight-word children | 2..10 and 16..24 | 257 |
| Nested eight-word children | The same ranges within the interior parent 1..65535 | 257 |
| Two 16,384-word children | 0..16384 and 32768..49152 | 9 |
| Refused overlap | 0..8 and its empty interior range 4..4 | 257 |

The `clock-first` build links the driver, clock and kernel in that order. The `clock-padded` build inserts 211 x86 NOP bytes on a 64-byte boundary immediately before the kernel object. Each arm uses one compiled kernel object in both layouts. A separate clock control increments once at the stop mark and checks the same full-root digest. [Original operands and digests](inputs.json) · [Clock](clock.c) · [Program driver](driver.c)

The original Xeon series admitted 64 of 87 attempted pairs over eight cells. All 222 child records, including 48 pilot children, passed the original argument, digest and paired-summary checks. In the fresh series using the original calibrated call counts, the gapped eight-word case measured 1.039× checked/Rust in the first layout and 0.971× in the padded layout. The nested case measured 1.025× and 0.960×. Two 16,384-word reversals measured 1.002× and 1.001×. Every admitted pair in both full series had zero sibling busy ticks and at least 98% whole-child CPU/wall utilization. The original checked export and fresh 8,711-byte C unit matched byte for byte. [Original child journal](original.json.gz) · [Original paired cells](original-paired.tsv) · [Two full and two bounded fresh series](qualification-linux.json)

```sh
./benchmarks/bench study stdlib-disjoint-range-reversal-clock
./benchmarks/bench study stdlib-disjoint-range-reversal-clock -- --full --cpu 16
./benchmarks/bench study stdlib-disjoint-range-reversal-clock -- --full --original-calls --cpu 16
./benchmarks/bench study stdlib-disjoint-range-reversal-clock -- --historical
```

The Linux x86-64-v3 source build requires Lean 4.19.0, Clang and Rust 1.88.0. The default runs 16 calls per child and two paired blocks in every cell. Full mode sizes both arms from the faster whole-child CPU pilot, targets 175 milliseconds per child and admits eight paired blocks per cell. `--original-calls` selects the recorded per-cell call counts. `--historical` regrades the original eight cells without starting native processes. The earlier guest-instruction study and the modern three-case native timing harness keep their own callers and measurement boundaries. [Marked range counters](../borrowed_ranges/README.md)

The checked caller, C clock, driver and Rust control are retained from the original source-host experiment. The checked source's import is relative to the staged public stdlib. These original project sources use Apache-2.0 WITH LLVM-exception. [License](../../../../LICENSE)
