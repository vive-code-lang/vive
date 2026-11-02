# Ordered append and scalar vector self-extension

These two studies measure one edit on a prepared collection. The native client starts and stops `CLOCK_MONOTONIC_RAW` around append or self-extension, then grades the resulting contents. The historical process records reproduce all 122 original table rows, including both arm medians, the paired median and the inclusive quartiles. [Original children, admission and source pins](original.json.gz)

| Study | Original input and treatments | Timed cells | Original children | Admitted pairs |
|---|---|---:|---:|---:|
| `stdlib-ordered-append-language-clock` | Nine destination and donor geometries for each word map and set, both link placements, checked Vive versus Rust and Clang++ | 72 | 1,444 | 576 of 578 |
| `stdlib-scalar-self-extend-clock` | Five operations on 65,536-word vectors, both placements, selected checked worker versus the alternate worker, initialized tail, Rust, ordinary Clang++ and matched Clang++ | 50 | 1,004 | 400 of 452 |

The ordered source is `b30c158c5` and its compiler is `3819e60fe`. An equal key takes the donor's pair. Both collections are then read in order, including the emptied donor. In the original interleaved map cells, checked time was 1.266–1.284 times Rust and 0.838–0.839 times Clang++. Interleaved sets took 2.461–2.481 times Rust. Moving one source key into a 65,536-key map took 0.689–0.696 times Rust across the two placements.

The self-extension source is `0f7f26db0`, issued by `5e75ceba6`, with the initialized-tail control at `904a86cbc`. Each child prepares a fresh vector outside the clock, extends it from the original range, and checks the complete result. On the original CPU34 schedule, the one-element spare-capacity call took 1.134–1.245 times matched Clang++. The spare middle-range call took 0.998 times Rust in both placements. All 50 clocks use word vectors. The source's independent word, binary32 and binary64 conformance program checks accepted and refused ranges and their complete payload bits.

```sh
./benchmarks/bench study stdlib-ordered-append-language-clock
./benchmarks/bench study stdlib-scalar-self-extend-clock
./benchmarks/bench study stdlib-ordered-append-language-clock --full --comparison historical
./benchmarks/bench study stdlib-scalar-self-extend-clock --full --comparison unification
./benchmarks/bench study stdlib-ordered-append-language-clock --full --source-checks /tmp/ordered-append-checks
./benchmarks/bench study stdlib-scalar-self-extend-clock --source-checks /tmp/scalar-extend-checks
```

The bounded entries use the interleaved map or spare middle range in both link placements, with two measured pairs per comparator. `--full` uses all original geometries, eight admitted pairs per cell and their actual calibrated repeat counts. The original primary schedules retain 288 ordered-append pilots and 100 scalar pilots. Fresh offered groups record each child PID, argv, complete digest, service duration, CPU and wall time, affinity and sibling ticks. `--raw FILE` streams each offer, including rejected groups. `--held-programs DIR` runs the retained Linux ELF tree with its original role and link-layout names.

The frozen comparison issues the same historical source with `b5df8260c` and `c6014b6e7`, and grades both link placements against independently compiled Rust and Clang++ controls. The after source view drops the retired storage import. The scalar worker's name is resolved by the chosen compiler's checked Lean graph before the original timer is inserted. `--source-checks` writes the original functional records to a new directory. The ordered full check also runs the separately published `375b87a0e` preserving source with the `36fcf7a4b` compiler. [Fresh Linux qualification](qualification-linux.json) · [Paired measurements](measurements.json.gz)

The optional ordered `--set-representation` comparison holds the original keys, set result, donor observation, driver, timer and link placement fixed. It compares the original Rust set with a Rust map carrying unit values and with the same map carrying one zero word per key, matching the checked set’s value representation. The full control runs eight four-role blocks on interleaved and separate inputs in both link placements.

On the Xeon Platinum 8573C, the fresh historical issuers admitted all 576 ordered-append and 400 scalar-extension pairs at the original operands, order and calibrated calls. The frozen comparison admitted 864 and 320 pairs. The two repeated bounded entries took 2.43 and 3.77 seconds with prepared programs. All 18 scratch-path programs matched the original file and text lengths. Mapping the compiler’s source-location strings back to the original directory reproduced all 18 whole ELF files byte for byte and passed 168 complete output checks. [Program and source-location controls](qualification-linux.json)

Across two seeds and both placements, an interleaved Rust map carrying a zero word took 1.952–1.967 times the append time of the same map carrying unit values. The unit map took 0.961–1.000 times the time of Rust’s standard set. The checked set took 2.440–2.506 times the standard set and 1.274–1.297 times the map with the matched word value. For scalar self-extension, the frozen checked one-word spare-capacity call took 1.251–1.347 times matched Clang++. A middle-range extension with spare capacity took 0.991–1.000 times matched Clang++ and 0.987–1.020 times Rust. [Fresh paired observations](measurements.json.gz)

Source-default execution requires Linux x86-64, Lean 4.19.0, Clang 18 and Rust 1.88. The sanitizer conformance checks require the matching Clang compiler-rt libraries. The scalar worker also uses the chosen compiler's Lean modules. Use `--repo` and `--cache` to select the source and build locations. An optional `--issuers` JSON file maps each exact revision to an object with a `core` directory. The prepared source-host qualification names the selected CPUs and their siblings. [Linux result and toolchains](qualification-linux.json)
