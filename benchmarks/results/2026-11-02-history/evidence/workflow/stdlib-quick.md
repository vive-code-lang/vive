# Warm standard-library benchmark command

The documented quick command took **30.582 seconds on Apple M5 Max** and **22.957 seconds on Intel Xeon Platinum 8573C**. Each invocation selected one input for each of 277 kernels from an existing 477-kernel, 2,098-input build. The clock includes catalog selection, native driver startup, per-case calibration, eight measurement blocks and writing the reports. Building and restoring the products happened before the clock started. [Benchmark commands](../../../../README.md)

```sh
./benchmarks/bench run --area stdlib --representative --quick --built "$BUILD"
```

| Host | Wall seconds | Child user seconds | Child system seconds | Four-arm block witnesses | Measured arm intervals |
| --- | ---: | ---: | ---: | ---: | ---: |
| Apple M5 Max | 30.582 | 20.832 | 4.324 | 2,216 | 8,864 |
| Intel Xeon Platinum 8573C | 22.957 | 21.982 | 0.932 | 2,216 | 8,864 |

Both hosts used seed 20261102 and the quick mode’s 1-ms sample target. Each case kept one native driver per arm. Before-unification Vive, after-unification Vive, Clang C++ and Rust produced the same output witness in every block. The hosts calibrated their call counts independently. The Xeon invocation used CPU 56 and its parked sibling accumulated one busy tick over the complete command. The machine-readable record includes every selected input, kernel, call count, pilot, block seed, arm order, interval and common witness. These are single observations of the warm developer command. [Complete observations](stdlib-quick.json.gz)

The selection includes three DefraDB cases, `defradb-cursor-single`, `defradb-limit-single` and `defradb-docid-early`. The measured builds used catalog revision `2111e6828` and the qualified portable DocID driver from `348c272f9`. At the one-call seed, the corrected early-key witness is 4 on both hosts. An earlier M5 run using the original driver took 28.840 seconds and is retained separately in the same record. [Portable corpus and operand results](../../diagnostics/portable-corpus-order/README.md)
