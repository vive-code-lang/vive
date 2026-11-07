# Rebuilding an embedded Core library

Editing `std/word_byte_lanes.vive` rebuilt eight Lean modules on the checked exporter’s import path. The previous build re-elaborated all 387 modules, including independent checker and runtime modules. Lake now tracks the structural-key source in `ViveKeySource` and the four sources used by scan kernels in `ViveScanSources`. The ordinary Lean imports carry these dependencies to their consumers. [Implementation](https://github.com/vive-code-lang/vive/commit/ffc0bc603) · [Issue #315](https://github.com/vive-code-lang/vive/issues/315)

| Build of `+NativeMain:olean` | Before, modules | After, modules | Before, seconds | After, seconds |
| --- | ---: | ---: | ---: | ---: |
| Cold | 387 | 389 | 61.83 | 64.06 |
| No change | 0 | 0 | 0.138 | 0.135 |
| Edit only the lane source | 387 | 8 | 65.26 | 2.27 |
| Restore the original bytes | 387 | 8 | 64.13 | 2.18 |

Each cell is one timed Lake invocation on the same Apple M5 Max with Lean 4.19.0. The baseline at `690b5b0fc` and candidate at `ffc0bc603` ran serially from source-only directories. The clock includes Lake startup and elaboration. The cold sample alone cannot establish a change in cold-build speed.

The warm exporter reported the deliberate syntax error at the embedded lane file. Restoring the file recovered the original generated C. Five exports covered typed octet search, ASCII prefix length, common prefix length, finite float input and a hash-map client. All five matched byte for byte. A full `lake build Vive nativeC` and a separate clean native build from the benchmark source-preparation API both emitted the same 22,481 bytes for the typed octet client. Native linking used Apple Clang and the pinned Lean distribution’s GMP and libuv libraries.

Run `make test-core-build-inputs` for the isolated regression. It checks that each embedded input invalidates its owner, that an unrelated Core module stays fresh, and that the lane edit reaches the exporter. Restore the timing scripts and module lists with `python3 scripts/artifacts.py restore core-embedded-source-build --from release`. Set `VIVE_CLIENT` to the original checkout’s `core/spec/examples/utf8-octet-search.vive` and put the pinned Lake toolchain on PATH. The scripts expect baseline and candidate Core roots named `core` and `after` beside them. [Raw observations](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/core-embedded-source-build-20261106.tar.gz)
