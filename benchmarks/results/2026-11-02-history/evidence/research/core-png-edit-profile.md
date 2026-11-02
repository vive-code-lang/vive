# PNG table-fold edit and Lean module compilation

The paired `WorkerBody.lean` compilations took a median of 3.83 user-CPU seconds before unification and 4.12 after it. The three pairs ran on the same Xeon CPU using Lean 4.19.0 and alternated compiler order. The earlier four whole-build cycles rebuilt the same 11 targets on both sides. Withdrawing the edit took 8.63 versus 9.23 seconds at the median, and restoring it took 8.49 versus 9.23 seconds. [Issue #197](https://github.com/vive-code-lang/vive/issues/197)

| Cycle | Before user / system / elapsed (s) | After user / system / elapsed (s) |
| --- | ---: | ---: |
| 1 | 3.83 / 0.12 / 3.96 | 4.12 / 0.12 / 4.24 |
| 2 | 3.80 / 0.15 / 3.96 | 4.09 / 0.14 / 4.24 |
| 3 | 3.83 / 0.13 / 3.97 | 4.24 / 0.18 / 4.43 |

Lean's per-declaration profiler measured a median 117 ms compiling the new `Emitter.versionBody` function, which renders a fast path and its fallback using the plan's guarded bounds facts. Compiling `emitBody` increased from 718 to 805 ms. Compiling `render` fell from 87.3 to 54.0 ms. These are elapsed timers for individual declarations. The 10 ms reporting threshold and other compiler phases leave part of the module CPU increase unattributed.

Prepare the two selected issuers with `./benchmarks/bench study core-dev-loop-png -- --side unification --cache /tmp/vive-dev-loop --prepare`. From each cached `core` directory, run the command below with `module` set to `Vive/Values/Native/WorkerBody.lean` for `b5df8260c` or `Vive/Core/Native/WorkerBody.lean` for `c6014b6e7`. Save each run separately and alternate the order. The paired whole-build observations are in `core-png-dev-loop-repeat.json.gz`.

```sh
/usr/bin/time -f '%U %S %e' lake env lean -Dprofiler=true -Dprofiler.threshold=10 "$module" \
  -o /tmp/vive-png-profile.olean -c /tmp/vive-png-profile.c
```
