# Sharing procedure calls

The default `inline` strategy expands small calls. It keeps shared Core procedures if a reachable call is recursive or the estimated expansion is large. Select `--calls shared` to retain every call or `--calls auto` to also fold single-use leaves when sharing a large acyclic graph. The [build guide](BUILDING.md#export-runtime-inputs) lists the export commands.

## Admission and failure

Arguments are evaluated left to right and copied into distinct slots before a call. Mutating a helper parameter cannot change the caller's value or another argument. Each reachable function has one procedure, with private generated names. Core checks both continuations of every call. A helper's failure propagates to the entry's scalar trap; it cannot publish a successful result. The exported entry returns false without changing the caller's result pointer on failure, including zero-argument calls.

Recursive procedures pass through Core's normal entry, return, loan and effect checks. Inference must determine the parameter and return contracts throughout the cycle. A call may cross Surface and Core implementations of a package interface. Recursive calls do not imply termination. Execution still needs memory and the reference machine uses fuel.

The emitter uses estimates of 128 expansions, 256 slots and 8,192 instructions to choose a strategy. Larger procedures and call graphs remain eligible for sharing. The report includes the selected strategy for automatic planning and for a fallback from inline. Source maps retain locations across procedures.

## Measured result

The fixed probe calls a four-step checked arithmetic helper 1, 2, 4 and 8 times. Its independent oracle uses an arithmetic-series formula. Both strategies passed 47 inputs through Core reference execution and native `-O2` and `-Os`, separately with Clang 18 and GCC 14. The [raw report](../docs/spec/results/surface-call-sharing.json) retains per-input observations, compiler versions, emitted sizes and flags.

| Calls | Core bytes, inline / shared | C bytes, inline / shared |
| --- | --- | --- |
| 1 | 1,434 / 1,548 | 3,013 / 3,252 |
| 2 | 2,534 / 1,881 | 5,338 / 3,905 |
| 4 | 4,734 / 2,575 | 10,029 / 5,231 |
| 8 | 9,134 / 3,965 | 19,412 / 8,071 |

Complete stripped test executables stayed **14,376 bytes with Clang** and **14,360 bytes with GCC**, at both optimization levels and for both strategies. They use the platform C library and loader; these are test executables, not complete deployment bundles.

Native object text was mixed. For eight calls, Clang `-Os` decreased from 479 to 468 bytes and GCC `-Os` from 533 to 525 bytes. GCC `-O2` increased from 581 to 604 bytes. Clang `-O2` was unchanged at 36 bytes. These observations support an explicit experiment, not a default optimization or a deployment-size claim. Single process timings are retained for diagnosis, not reported as performance gains.

A later exploratory 32-call control exceeds the inline slot budget. Shared emission passed Core reference and both native optimization levels on seven boundary inputs with both compilers. This demonstrates higher accepted composition within the current budgets. There is no inline binary to compare, so it is not a size win.

The separate [shared export corpus](../docs/spec/results/surface-shared-exports.json) covers 393 cases across 26 entries, including repeated actual arguments, mutation of private parameters, private zero-argument calls, short-circuit traps and domain failures. Clang `-O2` and GCC `-O0` are checked against independent expectations through both Core reference execution and a real Rust caller. This is finite evidence, not a compiler proof.

## Reproduce

Build Core's pinned `vive` and `nativeC` tools first. Use a fresh artifact directory for every run:

```sh
python3 surface/tests/exports.py --calls shared --cc clang --artifacts /tmp/shared-exports
python3 surface/tests/exports.py --calls shared --cc gcc --opt 0 --artifacts /tmp/shared-gcc
python3 surface/tests/call_sharing.py --cc clang --artifacts /tmp/sharing-clang --report /tmp/sharing-clang.json
python3 surface/tests/call_sharing.py --cc gcc --artifacts /tmp/sharing-gcc --report /tmp/sharing-gcc.json
```

Missing native tools fail the checks. Keep generated programs, objects, executables and logs outside Git. Broader descriptor sharing, resource cleanup sharing and application-scale retention studies remain separate planned work.
