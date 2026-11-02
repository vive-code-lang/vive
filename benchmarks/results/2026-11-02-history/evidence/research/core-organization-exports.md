# Foreign admission, slot names and joined worker compiler exports

These three replays time fresh `nativeC` processes and independently count Callgrind guest instructions. The first two keep a six-procedure read-only caller header and the full DefraDB service source graph. The third retains the WavPack encoder export request. Each original compiler pair sees the same command arguments and source. The pre- and post-unification compilers form a second pair.

| Study | Input | Original → trial CPU, ms | Trial/original Ir | Pre → post CPU, ms | Post/pre Ir |
| --- | --- | ---: | ---: | ---: | ---: |
| core-foreign-parameter-exports | read | 4.99 → 4.95 | 1.000× | 5.24 → 5.56 | 1.196× |
| core-foreign-parameter-exports | service | 60.67 → 61.28 | 1.000× | 61.63 → 84.01 | 1.464× |
| core-foreign-slot-exports | read | 5.14 → 5.37 | 1.000× | 5.34 → 5.77 | 1.195× |
| core-foreign-slot-exports | service | 61.52 → 62.73 | 1.000× | 62.30 → 84.84 | 1.464× |
| core-worker-function-exports | encode | 8.81 → 8.58 | 1.000× | 8.70 → 10.52 | 1.420× |

The Linux run contains 120 process clocks and 40 complete compiler instruction observations. The adjacent compressed report retains each process’s user and system CPU, emitted product extents, exact issuer revisions and paired order. These export measurements complement the separate Lean withdrawal/restoration studies.

Run any listed study with `./benchmarks/bench study ID -- --full --before-core /path/to/before/core --core /path/to/after/core --issuer stock=/path/to/original/core --issuer trial=/path/to/trial/core --counter-repeats 2`. See the [compiler receiver](../../../../studies/core/compiler_exports/README.md) for the frozen input and original issuer choices.
