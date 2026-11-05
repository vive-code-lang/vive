# Warm standard-library benchmark command

## Complete 2,113-input catalog

The quick command selected the same 277 kernels from the expanded catalog. Both hosts ran the corrected area selector at `726c68a43` against products built from `79e571d68`. Each recorded 2,216 four-arm blocks with a common output witness for before-unification Vive, after-unification Vive, Clang C++ and Rust. The clock includes selection, driver startup, calibration, timing and report writing. It begins after the native products have been built. [Every input, interval and witness](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/workflow/stdlib-quick-2113.json.gz) · [Complete build and verification](../../workflow/README.md)

```sh
./benchmarks/bench run --area stdlib --representative --quick --built "$BUILD"
```

| Host | Wall seconds | Child user seconds | Child system seconds | Measured arm intervals |
| --- | ---: | ---: | ---: | ---: |
| Apple M5 Max | 46.802 | 20.561 | 3.468 | 8,864 |
| Intel Xeon Platinum 8573C | 23.218 | 22.067 | 1.115 | 8,864 |

The Xeon used CPU 92 and its sibling accumulated zero busy ticks. On the M5, the sum of per-case wall times rose from 30.025 to 46.317 seconds relative to the earlier run below. The largest increase was `std-slice-sort-words-mixed`, which took 5.180 seconds wall time. Its 32 timed intervals totaled 36.516 ms and its four final calibration probes totaled 5.454 ms. Three later isolated runs measured driver startup, preflight, every calibration request, all timed requests and shutdown. Their complete case times were 99.728, 76.310 and 82.669 ms. The original 5.180-second stall remains unexplained. These are single observations of the developer command. Use the two-seed comparisons to assess changes in generated code. [Paired comparison](../../native-catalog/README.md)

## Earlier 2,098-input catalog

The documented quick command took **30.582 seconds on Apple M5 Max** and **22.957 seconds on Intel Xeon Platinum 8573C**. Each invocation selected one input for each of 277 kernels from an existing 477-kernel, 2,098-input build. The clock includes catalog selection, native driver startup, per-case calibration, eight measurement blocks and writing the reports. Building and restoring the products happened before the clock started. [Benchmark commands](../../../../README.md)

```sh
./benchmarks/bench run --area stdlib --representative --quick --built "$BUILD"
```

| Host | Wall seconds | Child user seconds | Child system seconds | Four-arm block witnesses | Measured arm intervals |
| --- | ---: | ---: | ---: | ---: | ---: |
| Apple M5 Max | 30.582 | 20.832 | 4.324 | 2,216 | 8,864 |
| Intel Xeon Platinum 8573C | 22.957 | 21.982 | 0.932 | 2,216 | 8,864 |

Both hosts used seed 20261102 and the quick mode’s 1-ms sample target. Each case kept one native driver per arm. Before-unification Vive, after-unification Vive, Clang C++ and Rust produced the same output witness in every block. The hosts calibrated their call counts independently. The Xeon invocation used CPU 56 and its parked sibling accumulated one busy tick over the complete command. The machine-readable record includes every selected input, kernel, call count, pilot, block seed, arm order, interval and common witness. These are single observations of the warm developer command. [Complete observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/workflow/stdlib-quick.json.gz)

The selection includes three DefraDB cases, `defradb-cursor-single`, `defradb-limit-single` and `defradb-docid-early`. The measured builds used catalog revision `2111e6828` and the qualified portable DocID driver from `348c272f9`. At the one-call seed, the corrected early-key witness is 4 on both hosts. An earlier M5 run using the original driver took 28.840 seconds and is retained separately in the same record. [Portable corpus and operand results](../../diagnostics/portable-corpus-order/README.md)
