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

## Foreign views, worker emission and reference memory

Four source-organization trials add seven edit selections. `foreign-parameters-admission` and `foreign-parameters-abi` compare `49819a41a` and `6b23f859e` on the original `31b0e9c92` writable-view change. `foreign-slots-admission` and `foreign-slots-rename` compare `f6b89aea9` and `18e0c7858` on the admission edit and original local scalar-slot renaming control. Both pairs compile and execute the six-root read-only host, check the invalid-span diagnostic, and reissue the four writable roots or their historical refusal.

`worker-context-planning` and `worker-joined-emission` compare `cd285aeb2` with `034ec506c`. The planning withdrawal replays `7d0662ad9` and compares the emitted WavPack object with the intact one over the actual encoder inputs. The emission withdrawal replays `66571d72b` and executes three checked joined workers through the pthread host. `reference-memory-release` compares `1cf238635` with the shelved `2863bb293` extraction, recompiles the reference execution modules and runs the full protected fault-stack and return traces against the linked Clang caller. The source deltas for the two unpublished compiler trials are retained in `history/` and applied to their published parents during preparation.
