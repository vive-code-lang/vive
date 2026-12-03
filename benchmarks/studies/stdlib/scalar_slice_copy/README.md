# Checked word and floating-point slice-copy clocks

This study compares two frozen Vive compilers on one slice-copy implementation. Each copies a disjoint range of initialized words, f32s or f64s. The witness reads the complete source and destination bit patterns after the clock stops, including floating-point payloads. For a comparison between your own revisions on overlapping ranges, use the [native range-move case](../../../cases/stdlib/slices/std_slice_ranges_word/README.md).

## Inspect the original observations

From the repository root, regrade the saved [process observations](original-observations.json.gz) with Python 3.11+. This command reads the archived run of the original single-compiler comparison against C++ and Rust. It reports 48 cells and 384 accepted pairs from 390 offers. It can run without building a compiler.

```sh
./benchmarks/bench study stdlib-scalar-slice-copy-frozen -- --history
```

## Run the pinned sources again

The two modes take fresh timings on the original copy geometries. The whole case copies all 65,536 elements. The interior case copies 32,768 elements into a 65,536-element destination. The other shapes cover an empty range and a short copy. Each shape runs at two link placements.

| Command | Comparisons | Default schedule |
| --- | --- | --- |
| `study stdlib-scalar-slice-copy-frozen` | Post-unification Vive against pre-unification Vive, Clang++ and Rust | 72 pairs, 144 children |
| `run.py historical` | Original Vive against Clang++ and Rust | 48 pairs, 96 children |

The default makes one timed call per child. To collect repeated measurements, add `--full` and select a CPU with a parked SMT sibling. The driver can discover its sibling from Linux topology. `--input f32-inside` selects one geometry.

```sh
work=$(mktemp -d)
./benchmarks/bench study stdlib-scalar-slice-copy-frozen -- --cache "$work/build" --output "$work/frozen.json"
python3 -I -S -B benchmarks/studies/stdlib/scalar_slice_copy/run.py historical --cache "$work/build" --output "$work/original.json"
```

Read `paired` in the output for median nanoseconds per call in each arm. `groups` retains the process observations and whether the pair passed the timing criteria. Compare the same input, placement and peer. [Clock driver](run.py) · [Original producer](../../../../core/bench/slice-range-transforms/copy_from_perf.py) · [C timer and digest](../../../../core/bench/slice-range-transforms/copy_cost.c) · [Checked range transfer](../../../../core/std/slice_range_transfer.vive)

A Git checkout containing the three named public revisions supplies the historical source. The Linux x86-64 build uses Lean 4.19.0, Clang and Clang++ 18 and Rust 1.88.0. `--lake` selects the Lean toolchain. `--historical-core`, `--before-core` and `--after-core` can select prepared SDKs. The historical source and compiler are both `da0a53f36cf905c21b1e51241d37bf73f6b11e19`. The frozen compilers are `b5df8260c36f9208b1617c1a51c9fc84aace0bed` and `c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd`. Preparation uses the original Git-pinned producer to check the three Core entries, emit C, link both layouts and compare all 72 single-call output witnesses. Subsequent commands reuse those products. `--original-products PATH` accepts the original worker's six linked executables under `inputs/copy`. [Source preparation](products.py)

## Qualification on the original host

The original Xeon Platinum 8573C worker recorded 356 calibration children and 390 two-child offers. It admitted 384 pairs, eight in each of the 48 cells. `--history` regrades all 1,136 child outputs, both arm orders, every accepted block and the original per-cell medians and quartiles. `--full` executes the 384 recorded accepted orders at their original calls per child. Each fresh accepted child must use at least 98% of its elapsed wall time on CPU, and its SMT sibling must record zero busy ticks. Failed offers and their raw process observations stay in the output. Frozen full uses eight fresh balanced blocks, keeps the original Rust/C++ per-cell batches and sizes each additional before/after pair from its matching C++ cell. [Original child observations](original-observations.json.gz) · [Original numerical table](../../../../core/bench/slice-range-transforms/results/copy-from-elapsed.tsv)

The source-built historical default took 0.464 and 0.414 seconds on a Xeon Platinum 8573C. The 72-pair frozen default took 0.381 and 0.382 seconds. The complete historical run admitted 384 of 396 offers in 152.916 seconds, and the frozen run admitted 576 of 583 offers in 221.950 seconds. The historical compiler reproduced all three original generated C files and object files byte for byte. An independent reference, Rust, release and sanitized Clang comparison checked 4,644 bit histories. [Linux qualification](qualification-linux.json) · [Fresh paired child observations](fresh-observations-linux.json.gz)
