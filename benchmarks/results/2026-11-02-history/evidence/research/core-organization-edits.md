# Incremental builds for foreign calls, worker emission and reference execution

Seven original compiler edits were withdrawn and restored in the source before and after each historical change. All 28 builds completed and ran their protected client. Each of the 14 compiler binaries returned to its intact bytes after restoration. The table gives seconds through `lake build`, followed by the number of rebuilt targets per side. The accompanying data also records the clock through the executable client, child user and system CPU, sampled Lean module CPU and changes to generated products.

| Selection after `core-dev-loop-` | Original stock / trial | Stock withdraw / restore (s) | Trial withdraw / restore (s) | Stock / trial targets |
| --- | --- | ---: | ---: | ---: |
| `foreign-parameters-admission` | 49819a41a / 6b23f859e | 18.89 / 19.42 | 12.28 / 12.99 | 24 / 17 |
| `foreign-parameters-abi` | 49819a41a / 6b23f859e | 19.40 / 19.79 | 19.01 / 20.31 | 26 / 28 |
| `foreign-slots-admission` | f6b89aea9 / 18e0c7858 | 35.04 / 36.35 | 18.41 / 19.69 | 40 / 24 |
| `foreign-slots-rename` | f6b89aea9 / 18e0c7858 | 35.41 / 35.42 | 35.44 / 35.75 | 38 / 39 |
| `worker-context-planning` | cd285aeb2 / 034ec506c | 11.56 / 11.38 | 4.07 / 4.27 | 9 / 9 |
| `worker-joined-emission` | cd285aeb2 / 034ec506c | 11.58 / 11.58 | 11.06 / 11.08 | 9 / 10 |
| `reference-memory-release` | 1cf238635 / 2863bb293 | 52.18 / 52.41 | 44.71 / 44.89 | 33 / 34 |

The foreign-slot admission edit rebuilt 40 targets in the original layout and 24 in the trial. The worker-planning edit rebuilt nine targets on both sides. Its stock withdrawal spent 3.85 sampled user-CPU seconds in `WorkerBody.lean`, compared with 0.25 in the trial. Both clients verified all 10,752 WavPack inputs, including 2,516 refusals with a visible caller-buffer change. The joined-emission edit uses the original three-root host for `paint_split`, `read_split` and `joined_tail`.

Run one selection with `./benchmarks/bench study core-dev-loop-worker-context-planning -- --cache /tmp/vive-dev-loop`. Add `--side both` for the original source pair. The first invocation builds its pinned issuer. Later invocations reuse that issuer and time each real edit. These historical organization pairs are independent of the pre/post-unification comparison.
