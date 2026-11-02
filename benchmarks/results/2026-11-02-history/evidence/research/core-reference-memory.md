# Reference memory release and disposal

The original and experimental compilers are `1cf238635` and `2863bb293`. The selected compilers are `b5df8260c` and `c6014b6e7`. Each interpreter runs the same three public allocation-denial histories. The disposer also checks the same terminal digest at five fixed collection shapes. Timings cover complete seeded reference batches, with separate whole-process guest instruction counts.

| Shape | Length | Calls per batch | Original → trial batch, ms | Pre → post batch, ms | Post/pre Ir |
| --- | ---: | ---: | ---: | ---: | ---: |
| buffer | 256 | 256 | 3.534 → 3.407 | 3.507 → 3.070 | 1.0007× |
| buffer | 4096 | 24 | 5.484 → 5.183 | 5.235 → 4.790 | 0.9979× |
| compact | 256 | 256 | 4.574 → 4.503 | 4.418 → 4.151 | 1.0003× |
| indexed | 256 | 256 | 3.685 → 3.538 | 3.527 → 3.263 | 1.0004× |
| record | 8 | 8192 | 4.548 → 4.541 | 4.626 → 4.180 | 1.0006× |

The 480 elapsed observations span 24 blocks per shape and compiler. The 20 independent disposal instruction counts and 12 reference CLI counts retain each result. The public disposer selection also includes the original 4,096-byte buffer.

The compiler side exports five source graphs in 120 fresh process observations and 40 Callgrind observations.

| Study | Input | Original → trial CPU, ms | Trial/original Ir | Pre → post CPU, ms | Post/pre Ir |
| --- | --- | ---: | ---: | ---: | ---: |
| reference-memory | stack | 3.95 → 4.07 | 1.000× | 4.33 → 4.56 | 1.122× |
| reference-memory | escaping | 5.11 → 5.23 | 1.000× | 5.52 → 5.85 | 1.199× |
| reference-memory | defra | 54.78 → 54.89 | 1.000× | 61.54 → 82.79 | 1.466× |
| reference-memory | mpeg4 | 10.51 → 10.41 | 1.000× | 11.00 → 12.92 | 1.296× |
| reference-memory | g711 | 57.47 → 58.07 | 1.000× | 58.72 → 58.01 | 1.022× |

The larger post-unification compiler costs are part of [issue #89](https://github.com/vive-code-lang/vive/issues/89). The execution rows above measure the reference interpreter. Use `./benchmarks/bench study core-reference-memory-execution -- --help` or `./benchmarks/bench study core-reference-memory-exports -- --help` to select a compiler pair or one of the retained workloads.
