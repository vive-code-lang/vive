# Production Core bodies moved to Surface

113 procedures moved across 92 files. They include 18 stdlib procedures, 9 DefraDB procedures and 86 FFmpeg procedures. Thirty-three borrow byte buffers. The existing callers, physical frames and native ABI are preserved. The original Core bodies are recorded at [the baseline revision](https://github.com/vive-code-lang/vive/tree/2d03dfdce94e42611aa15a46066918e850d6ec19).

The inventory covered 4,311 procedure declarations in 687 production source files. It excluded frozen examples, benchmarks, conformance inputs, retained historical material and independent correctness oracles. Of 188 authored candidates that reached native comparison, 113 passed. The remaining production code includes multi-output state machines, ownership and loan transfers, generic implementations, native-provider calls, and mutable or multiple-view procedures. The study does not establish that every unconverted procedure is inexpressible in Surface.

Of the 4,123 unscreened declarations, 1,895 use generic, nominal, inferred or other typed frames. Among the remaining physical scalar/view frames, 761 have no fresh result, 590 have multiple fresh outputs, 430 combine one output with writable or multiple views, 310 contain calls, and 137 have one output without calls. These are disjoint source-shape counts. The last 137 are the smallest group to examine individually in a further lift. The 430 writable or multi-view procedures are a larger opportunity for the frontend's borrow and effect model.

## Native runtime

The M5 Max used Apple Clang 21.0.0. The Xeon Platinum 8573C used Clang 18.1.3. Both arms on each CPU used the same compiler, C ABI, optimization flags, native driver and input tapes. The 113 landed entries each agreed with the historical Core on their selected results and observable caller state. Each CPU replayed 188,404 inputs in the differential screen. The observation path separately consumed retained scalar arguments on both success and refusal.

* **109 entries** generated identical machine instructions on both CPUs. For the 109 entries, the complete per-entry object files matched on each host as well.
* **Four entries** qualified through native timing on at least one CPU: `http_hex`, `mkv_end_tick`, `resize_index` and `physical_extent`. For differing code the screen used two input distributions. The one-sided 95% order-statistic upper bound for the paired median Surface/Core runtime ratio had to be at most 1.00 on both. The candidates that passed repeated the comparison on the same images for 99 paired trials of two million calls. Identical instructions and repeatably faster code qualified equally.
* **Seventy-two of 73 unchanged public caller exports** had identical instructions on both hosts. Code sections and their relocations also matched. The other caller was the AV1 sequence-header parser. Twelve additional roots reached foreign functions that need a host provider on both arms and could not be timed with the standalone caller driver.

| AV1 sequence-header parser | M5 Core | M5 Surface | Xeon Core | Xeon Surface |
|---|---:|---:|---:|---:|
| Representative tape, ns/call | 56.7 | 31.9 | 55.4 | 49.1 |
| Boundary tape, ns/call | 58.0 | 31.8 | 56.9 | 49.2 |

The unchanged caller exercises the lifted `av1_advance` helper. Each row uses the same 256 inputs in both languages. The table shows medians of 61 interleaved pairs. These are sequence-header calls, not throughput for an entire encode or decode.

**Five apparent wins were rejected after inlining.** Substituting one candidate at a time tied `ascii_radix_digit` to signed integer parsing, `span_digits` to six JSON parsing callers, `i64_checked_add` to saturation and timestamp rescaling, `ima_required` to ADPCM plane decoding and `rice_fold` to FFV1 decoding. Restoring those five Core bodies recovered the original caller instructions. Other rejected rewrites include `y4m_seek`, which took longer on both CPUs. The raw reports preserve failed candidates as well as wins.

## Compile and rebuild time

The independent cohort contains 108 actual bodies and 84 fresh-result exports. The other five procedures forward to real AMR and image-format callees. They were qualified with their original module imports. Seven trials contributed to each median below. Every number is milliseconds of wall time.

| Operation | M5 Core | M5 Surface | Xeon Core | Xeon Surface |
|---|---:|---:|---:|---:|
| Load and check the 108 bodies | 25.5 | 88.5 | 44.3 | 172.5 |
| Load through C export, 84 roots | 44.7 | 109.0 | 57.9 | 200.6 |
| Clang compile those 84 C objects | 386.6 | 389.8 | 113.1 | 113.6 |
| Cold package build | 346.6 | 437.4 | 352.2 | 561.2 |
| No-op package build | 171.6 | 168.0 | 114.8 | 115.3 |
| Rebuild after changing one helper | 320.6 | 426.4 | 349.4 | 569.2 |

The package includes a small exported helper alongside the 108 bodies. A no-op hit the cache and compiled zero objects in both languages. A helper edit rechecked one procedure and recompiled one object in both. A cold or changed package still pays to start Python and lower its authored source graph. The file loader starts one isolated Python interpreter for the graph and enters the regular Core checker afterward. This fixed cost matters for tiny CLI invocations.

### Scaling

The procedure-count sweep doubles from 16 to 1,024. A second layout spreads four procedures per imported file, reaching 256 files. On the largest four sizes, least-squares fits to log(time) against log(count) gave the following exponents. An exponent of 1 means doubling the input doubles the time.

| Independent variable | M5 isolated Surface frontend | Xeon isolated Surface frontend |
|---|---:|---:|
| Procedures in one file | 1.007 | 0.972 |
| Procedures across imported files | 1.008 | 0.960 |
| Operations inside one procedure, 8–192 | 0.887 | 0.876 |

A complete check of 1,024 imported procedures took 274 ms on M5 and 653 ms on Xeon, against 54 ms and 93 ms for Core. Below-quadratic growth on these workloads is an empirical result. The measurements do not give a worst-case bound for every Surface feature or every package topology.

## Source tokens

Counts use tiktoken's `o200k_base` encoding. The body count excludes the physical frame and `surface` marker. The procedure count includes the whole authored definition, delimiters, retained result place and frame. Complete files include comments, imports, and procedures left in Core. Token efficiency was recorded independently of the native admission decision.

| Authored material | Core | Surface | Reduction |
|---|---:|---:|---:|
| 113 implementation bodies | 6,233 | 4,014 | 35.6% |
| 113 complete procedures | 8,585 | 6,753 | 21.3% |
| 92 complete containing files | 190,806 | 188,974 | 0.96% |

| Complete procedures by module | Count | Core | Surface |
|---|---:|---:|---:|
| Standard library | 18 | 1,465 | 1,112 |
| DefraDB | 9 | 856 | 612 |
| FFmpeg | 86 | 6,264 | 5,029 |

102 procedures shrank, one stayed level, and ten grew by one to eight tokens. The largest absolute reduction was the CBOR head-size calculation, from 143 tokens to 77. The exact word shift went from 73 to 33. Straight-line bit operations sometimes grew because an explicit destination, braces, return and terminator cost more than the two Core instructions they replaced.

The present aggregate misses the 2× source target. The largest removable costs are the repeated physical frame and result declaration, the body-marker and return spelling on tiny procedures, and explicit domain conversions around byte loads. The next syntax experiments should infer those contracts from a single shared declaration and compare entire authored files. Whole-task agent token costs require a separate experiment.

## Reproduction and evidence

The [study guide](../../studies/core/surface_lift/README.md) gives the build and measurement commands. The immutable asset includes candidate patches, per-procedure input counts, raw paired trials, caller attribution, token counts, build-cache observations and both scaling sweeps. Restore it with `python3 scripts/artifacts.py restore surface-lift-20261116 --from release`. [Download the evidence](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-production-lift-20261116.tar.gz).

The mixed-file and mixed-package integration check, stdlib collection suite, QOI native binding check, and paired specification check each exited 0. After integrating the concurrent owner-call change, the combined Surface suite ran 2,876 tests with 38 skips and exited 0. A preceding full run exposed a missing argument on the module import adapter. Forwarding the consumed-owner inputs fixed the 82 affected test errors.
