# Cost of resolving a Surface call

We ran the compilers at `979bca5249` and `67f2e8300` on the **same sources** from the earlier revision using Lean 4.19 on Apple M5 Max and Xeon Platinum 8573C. The input programs include the AAC two-loop search, Vorbis parser, B-tree library and generated import graphs. The clocks below measure compiler wall time in milliseconds. The public consumer studies measure [edit through test](../2026-11-17-public-consumers/README.md) and [native execution](../2026-11-17-typed-clients/README.md).

## Loading and lowering a module

The clock starts inside the compiler, reloads the source closure, resolves declarations and lowers every procedure body into Core. It stops after counting the resulting instruction lines, before Core admission. Each observation is the median of five warm iterations within one process. The table reports the median of 12 process pairs with alternating order after a discarded warm-up pair. The M5 was also handling builds during the study, so small differences are sensitive to contention.

| Input | M5 before | M5 after | Xeon before | Xeon after |
|---|---:|---:|---:|---:|
| AAC | 5.63 | 4.89 | 11.60 | 9.83 |
| Vorbis | 0.60 | 0.52 | 1.34 | 1.10 |
| B-tree | 15.55 | 12.71 | 36.32 | 28.63 |
| 16 imports | 1.08 | 1.11 | 0.90 | 0.83 |
| 64 imports | 3.88 | 3.90 | 3.38 | 3.27 |
| 256 imports | 14.65 | 14.93 | 13.26 | 12.87 |
| 128 private helpers | 2.19 | 1.39 | 4.36 | 2.61 |
| 512 private helpers | 7.73 | 4.79 | 16.32 | 10.05 |
| 1024 private helpers | 15.02 | 8.94 | 34.05 | 20.48 |

The import graphs have one caller, N imported modules and one shared leaf. The private-helper cases put N private definitions in one provider and N calls to its public function in one importer. During integration, updating a scope created a lookup closure referring to the previous scope. Each call could traverse N earlier closures. Sharing one optional package resolver removes that quadratic work. The compiler also reuses the parsed header through body lowering and solves for omitted types only when a private declaration or call result requires inference. In a separate paired M5 run, the 1,024-helper case fell from **31.29 ms at `00b6d8bb1` to 9.35 ms at `67f2e8300`**. The full FFmpeg replay produced identical C and Clang objects before and after these compiler speedups. [Replay scope](README.md)

## Time to a result in a fresh process

Each observation spans launching `vive check` through reading its result and exit status. The private import and conflicting edit exercise the rejection path. The other inputs include successful Core admission. The table reports the median of 12 alternating pairs after a discarded warm-up pair.

| Input | M5 before | M5 after | Xeon before | Xeon after |
|---|---:|---:|---:|---:|
| private import | 30.94 | 29.76 | 43.42 | 42.44 |
| conflicting edit | 29.37 | 31.17 | 41.62 | 42.08 |
| AAC | 68.34 | 67.90 | 110.58 | 110.25 |
| Vorbis | 33.62 | 34.34 | 46.51 | 46.47 |
| B-tree | 77.53 | 74.73 | 121.98 | 116.09 |
| 16 imports | 31.82 | 33.56 | 44.54 | 45.01 |
| 64 imports | 36.53 | 36.27 | 54.04 | 54.55 |
| 256 imports | 59.97 | 58.66 | 72.67 | 73.87 |

The graph-driver diagnostic locates the call to `pad_count` and the private foreign declaration in `access.vive`, then suggests the public binding syntax. For the conflicting edit, the diagnostic names the live reference and its latest binding at line 7. An earlier use of the same reference slot pointed at a different value. The measured time ends when this information reaches the caller.

## Reproduce

Set `before` and `after` to checkouts of the two revisions. Copy the updated `core/bench/surface/FrontendClock.lean` into the earlier benchmark checkout so both clocks support `--load`. In each checkout build `vive` and `surfaceFrontendClock` using the pinned Lake executable. Run the commands below from a checkout containing the study at `18437d36d` or later.

```sh
study=benchmarks/studies/core/surface_frontend_cutover/interfaces.py
a="$before/core/.lake/build/bin"
b="$after/core/.lake/build/bin"
python3 "$study" check "$a/vive" "$b/vive" "$before"
python3 "$study" load "$a/surfaceFrontendClock" "$b/surfaceFrontendClock" "$before"
python3 scripts/artifacts.py restore interface-latency-20261117 --from release
```

The restored JSON files under `benchmarks/results/2026-11-17-module-interfaces/raw/` contain individual timings, diagnostic text and lowered instruction counts. The `lookup-m5.json` run uses the intermediate compiler as its control.
