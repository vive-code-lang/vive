# Incremental compiler edits

With the same one-line remaining-field guard and protected Clang client, the unified compiler took 30.41 seconds to rebuild after withdrawal and 30.40 seconds after restoration. The pre-unification compiler took 14.26 and 14.18 seconds. Child CPU rose from 13.84/13.76 to 29.49/29.41 seconds. Both restored nativeC binaries matched their respective originals byte for byte, and both passed the checked bounded-copy and PNG-row clients.

The former worker module imported the remaining-field analyzer directly. The unified optimizer pipeline imports the analyzer and defines plan data used by native frames. The native frames module imports the whole pipeline. An edit to the analyzer rebuilt 27 targets, including host ABI, C export, emitter, operands, instructions and worker rendering. The same edit rebuilt ten targets before unification. The certificate proof stayed current in both compilers. The analyzer itself used 7.53/7.44 sampled CPU seconds before and 8.25/8.30 after, while other Lean modules went from 3.52/3.60 to 17.79/17.66 seconds.

The first matched PNG edit took 8.37/8.56 seconds before and 9.17/9.08 after. Four further alternating cycles on a dedicated Xeon reproduced the difference in all eight directions. Withdrawal medians were 8.63→9.23 seconds and restoration medians 8.49→9.23. Both compilers rebuilt eleven targets, with different native-rendering and CLI dependencies. The two edited LinearByteFold modules added 0.05–0.07 sampled CPU seconds. Native.WorkerBody added 0.30 seconds, Native.Lowering took about 0.22 seconds more than the two former worker-emission modules, and the service/CLI difference contributed about 0.13 seconds. The per-module observations localize the rebuild cost. The individual declarations responsible for that cost remain open. [Four paired cycles](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/research/core-png-dev-loop-repeat.json.gz)

| Original source-organization experiment | Stock compiler, withdraw / restore (s) | Trial compiler, withdraw / restore (s) | Stock through Clang client (s) | Trial through Clang client (s) |
| --- | ---: | ---: | ---: | ---: |
| PNG table conversion | 19.49 / 19.68 | 7.27 / 7.26 | 19.88 / 20.07 | 7.66 / 7.65 |
| Forwarded result fields | 19.50 / 21.00 | 17.86 / 19.29 | 19.81 / 21.30 | 18.37 / 19.59 |
| Remaining-field certificate | 30.00 / 29.90 | 21.98 / 21.92 | 30.43 / 30.33 | 22.44 / 22.43 |
| Native emitter import | 22.30 / 22.29 | 16.97 / 17.07 | 22.73 / 22.73 | 17.41 / 17.51 |
| Recursive record admission | 29.38 / 30.00 | 11.07 / 11.27 | 29.65 / 30.28 | 11.34 / 11.54 |
| Shared-word slice instruction | 29.41 / 29.59 | 28.27 / 28.20 | 29.68 / 29.86 | 28.55 / 28.48 |

The PNG split rebuilt ten targets in either layout. Its large reduction came from moving the loop implementation out of the edited module. The record-declaration split shortened the recursive-admission edit while the independent shared-word instruction control remained close to its original cost. The source pins, rebuilt modules, C and linked product sizes, sampled Lean process ticks, child CPU and all 32 measured edit directions are in the [measurement record](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/research/core-dev-loop.json.gz).

These are serial incremental Lake builds on CPU 26, with Lean 4.19.0 and the original Clang 18 clients. The six historical compilers in the first interval ran 11:13:33–11:17:37 UTC. The other historical and selected-issuer comparisons ran 11:37:21–11:44:15 UTC. Initial materialization and warming have separate fields. The Linux process sampler records observed CPU ticks at 20 ms intervals. Whole-child CPU comes directly from the operating system.

Run `./benchmarks/bench study core-dev-loop-remaining -- --side unification --cache /tmp/vive-dev-loop` for the regression. Use `--side both` on one of the six study IDs to reproduce its historical source comparison. The [study guide](../../../../studies/core/dev_loop/README.md) lists the actual clients and preparation options.
