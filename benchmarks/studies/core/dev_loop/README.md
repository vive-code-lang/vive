# Incremental Core compiler builds

Each study withdraws and restores a real compiler edit, runs the normal Lake build, and executes its maintained Clang client. The compiler clock ends after nativeC and the required proof target. The client clock includes that build and the checked exports, Clang compilation and host checks. The reports retain the actual rebuilt targets, child user and system CPU, sampled Lean process ticks, generated product sizes, changed products, and whether restoring the edit reproduced the original nativeC executable byte for byte.

| Selection after `core-dev-loop-` | Historical source pair | Client |
| --- | --- | --- |
| `png` | `0337c7b0e`, `a5a5849ac` | Five PNG exports, 12 independently checked RGBA/gray16 images and short-frame refusal |
| `record-fields` | `28fbc264`, `5cbb7afec` | Two forwarded and three staged result-field programs |
| `remaining` | `2f836883`, `fd3cd34e` | Wide-field guard, its proof target, bounded copy and checked PNG row |
| `remaining-import` | `ece952c1`, `38611105` | The same guard after moving native emitter imports |
| `record-declarations` | `50366e5e`, `8b0adb45` | Recursive declaration admission and five exports linked to the owning-vector client |
| `slice-instruction` | `50366e5e`, `8b0adb45` | Shared-word slice instruction on the same two compiler trees and client |

Use Linux, Git history for the listed commits, Lean 4.19.0, Clang and zlib headers. The first call builds the selected source snapshot in a private cache. Run the preparation separately to keep that cost out of a development loop.

```sh
./benchmarks/bench study core-dev-loop-png -- --prepare --cache /tmp/vive-dev-loop
./benchmarks/bench study core-dev-loop-png -- --cache /tmp/vive-dev-loop --check-only
./benchmarks/bench study core-dev-loop-png -- --cache /tmp/vive-dev-loop --report /tmp/png.json
./benchmarks/bench study core-dev-loop-remaining -- --side both --cache /tmp/vive-dev-loop
./benchmarks/bench study core-dev-loop-png -- --side unification --cache /tmp/vive-dev-loop
```

The default measures the historical trial, including both directions. `--side stock` selects its original comparison. The PNG conversion and the remaining-field guard are present in both selected Vive issuers, so `--side before`, `after` or `unification` measures those same operations on b5df8260c and c6014b6e7. `--artifacts DIR` preserves the intermediate generated C, Clang programs and Lake logs. Use a new artifact directory for each run. `--check-only` verifies that the withdrawal applies and executes the intact client, without measuring an edit.

Compiler development latency has no interchangeable C++ or Rust runtime arm. Use the native workload and handoff studies for those language comparisons. The Linux process samples use a 20 ms poll, so the last observed ticks can undercount the tail of a short Lean invocation.
