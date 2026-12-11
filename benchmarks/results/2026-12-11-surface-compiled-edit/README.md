# Fresh diagnostic CLI: a failed helper and its repair

**Keep the snapshot observer opt-in.** On the [named-export module](../../../surface/tests/named-exports/left.vive), parsing once preserved every diagnostic but did not meet the study's 10% end-to-end latency threshold. The larger improvement in the [warmed, interpreted study](../../../docs/research/math-corpus-coverage/experiments.md#reuse-a-parsed-module-without-reusing-diagnostics) is not a prediction for a fresh command on this two-function file.

| Edit state | Ordinary median (ms) | Snapshot median (ms) | Median paired ratio | Paired ratio band |
| --- | ---: | ---: | ---: | ---: |
| Broken private helper | 87.05 | 84.65 | 0.966 | 0.913-1.0001 |
| Original helper restored | 85.74 | 82.12 | 0.974 | 0.919-0.997 |

The 12 pairs per state alternate which arm goes first. Ratios are snapshot / ordinary for the same pair, not ratios of the two medians. The band is the third to tenth ordered ratio. Both upper bounds had to be below 0.90. The failed-edit band includes parity. These observations describe two processes on one WSL2 host, not fresh OS caches, sustained editor sessions, arbitrary modules or parser-only speed.

## What ran

- [Runner and replay recipe](../../../surface/tests/editing/diagnostic-islands/README.md#time-a-failed-edit-and-its-repair-with-native-binaries) at `5a2aaa63c3`; compiler sources and fixtures at `d468b69e3b`. Linux x86-64, Intel Core Ultra 9 185H, Python 3.12.7, Lean 4.19.0 (`6caaee842e94`), Clang 18.1.8. Both executables are native ELFs; their SHA-256 digests are in the receipt.
- To stay within the host's disk reserve, 859 distinct Lean modules were compiled to C in RAM. Both arms used host Clang `-O3 -DNDEBUG -fPIC -fwrapv`, the checked-out native regular-file reader and the same shared Lean runtime. The first link exited 1 because the host Clang could not locate `ld.lld`; linking the completed objects with the pinned distribution's absolute linker path exited 0. No interpreter launcher or previous binary supplied a measured report.
- `compiled_edit.py` exited 0. All 48 timed CLI reports matched the independent expectations and each other within an edit state. One changed byte in `step` gave `S_NAME` at 3:33; the caller at 4:37 was `not-run`. Repair restored the exact original report. Both arms rejected the preceding revision in both directions (exit 2). On the repaired module the compiled driver returned 4 for `left(3)` (exit 0) and a trap for `left(7)` (exit 1).
- The original `check.py` and the scaled `compare.py --extra-functions 20 --rounds 1` both exited 0 with these same binaries, before timing. They cover edits during selection, provider/profile fences and the blocked caller. The timed run included Python startup, native startup, revision hashing, IPC, checking, stdout and process exit. Writes to the fixture, assertion checks and repaired executions were outside the clock.

## Inspect the observations

Restore the [released samples and complete reports](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-compiled-edit-20261211.tar.gz) from the repository root:

```sh
python3 scripts/artifacts.py restore surface-compiled-edit --from release
jq '{fixture, images, summary, observations: (.samples | length)}' surface/tests/editing/diagnostic-islands/compiled-edit-20261211.json
```

Receipt SHA-256: `9fedd8e68fe1e2535932b40d680bdc0ad9045f1dbc8a1c41eaedc531ee9a26f5`.
