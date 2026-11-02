# Hash storage and policy instructions

These five Linux studies execute the original checked procedures and their independent Clang++ or Rust controls under Callgrind. Each child checks the returned value against the original observation. The default runs 4–20 marked programs per study. Pass `--full` to select every original input and source role.

| Study | Original marks | Measured operation |
| --- | ---: | --- |
| `hash-default-set-storage-instructions` | 27 | Two complete set lifetimes after a warm-up, across nine sizes, two Vive storage implementations and Clang++ |
| `hash-default-map-storage-instructions` | 81 | Four- and eight-slot map lifetimes, the earlier public map, direct first reserve, fast first insertion and Clang++ |
| `hash-map-storage-phase-instructions` | 30 | Separate insertion, lookup and destruction windows for Vive and Clang++ over one or 64 maps |
| `hash-policy-delivery-instructions` | 100 | Five implementations of the seed-23 rotating and collision map/set histories against Rust |
| `hash-policy-e2-instructions` | 16 | Eight seed-17 E2 map/set histories against Rust, with both reservation states |

The map series retains the distinction between the direct map symbol and the warmed caller. In the phase study, preparation creates the maps and makes any requested reservation. Each input then marks just one of insertion, lookup or destruction twice. The raw instruction total and divisor are both available, so a 64-map batch retains its original per-map units. The set and map series use ordinary Clang++ standard containers. The policy histories use the original Rust hash builder with the same key and seed.

The seed-23 policy study retains all 100 original process observations. Its 50 Rust values and the 10 checked fewer-probe values agree with `hash-policy-initial-instructions`. The other four checked implementations have 40 distinct counts. The eight E2 input geometries use a separate seed and provider.

The source capsule contains the workload, its reachable checked modules and the independent caller sources. Git object IDs identify tracked inputs. The original workload used five Core compiler revisions. `--edition before` and `--edition after` reissue the same source operations with the two unification compilers. Original quantitative inputs are in `original.json.gz`. `--issuers` selects prepared compiler/runtime roots, and `--products` can select the recovered original executables. An empty cache stages each compiler from the public Git repository.

Use Linux x86-64, Lean 4.19, Clang 18, Rust 1.88 and Callgrind 3.22 for the recorded comparison. For example, `./benchmarks/bench study hash-map-storage-phase-instructions --full` runs all 30 phase observations. `--raw` retains the individual Callgrind files.


## Linux results

All 254 original outputs and raw counts matched both in the recovered executables and in the source builds. The five bounded CLI calls reproduced 54 marks. Thirty original emitted C files matched byte for byte. The four earlier opt-in providers at `bcf84e61` matched the entire linked machine-code section of their original executables. The nearby four emitted units are from the later `c7ef7303` checkpoint.

The 254 marked counts and returned values agreed between the before- and after-unification compilers. All 34 checked provider objects were byte-identical. The complete program text changed when linked with the two runtimes. A separate Rust 1.97.1 run changed all 58 Rust counts and left all 58 checked counts equal to the original. The 1.88 control supplies the historical comparison.

The existing first-backing study independently reissued the 27 direct and 36 warmed initial-capacity map counts and the 588 allocation rows. Its wider allocation and elapsed cohorts remain separately selectable through `stdlib-xatu-map-first-backing`.
