# Lexical calls, shared readers and compiler memory

On an M5 Max we compared the [reviewed compiler](https://github.com/vive-code-lang/vive/commit/d3d53a8b37fd639fa872186820dbe3700f38999a)
with the [integrated compiler](https://github.com/vive-code-lang/vive/commit/232ccb688946e775bffa1212875009db01bfff3d).
Both used Lean 4.19.0. The integrated revision includes the concurrent Surface
change for ordinary ownership duties across scalar matches.

## Moving a procedure between files

The public Surface check operation and `core/.lake/build/bin/vive check`
agreed on every tracked `.vive` file in the two ports and the standard library.
We compared each file as a standalone root, using the persistent Surface
driver and a fresh Core process. The original Surface driver rejected all
3,623 indented `fn` files that Core accepted.

| Tree | Both accept | Both reject |
| --- | ---: | ---: |
| FFmpeg | 3,529 | 55 |
| DefraDB | 147 | 0 |
| Standard library | 153 | 0 |

In the broader tracked corpus, all 5,236 successful roots from the
[preceding module study](../2026-11-17-module-interfaces/README.md) still
passed. The integrated tree admits 5,243 of 6,442 roots. The total includes
rejection fixtures and files that require a package context.

An ordinary call follows the imports of the file that defines its body.
Eleven AAC modules now declare 31 caller-supplied bindings with `import proc`.
The [source-form tests](../../../core/tests/integration/source_forms/logical_calls.py)
exercise a local helper, an imported helper and an explicit provider through
success and refusal. The [collection client](../../../core/bench/shared-iteration/map.vive)
reads a map's length while a shared loan is live.

## Generated output and reuse

Replaying the preceding study's 2,147 FFmpeg requests against each compiler
and its corresponding sources succeeded on both sides. Three CBS requests
needed the same explicit trust flag for `job.vive` on both sides. Across
733 features, all 5,391 outputs matched byte for byte, including 5,210
C units. The comparison covered 69,945,416 bytes. Native runtime was outside
this measurement.

On M5 all 126 migrated provider recipes built successfully and retained their
archive timestamps on an immediate repeat. Stock and substituted device probes
matched for OpenAL on M5 and for OpenAL, PulseAudio, ALSA driver and PulseAudio
context on Xeon. The [native consumer test](../../../core/tests/integration/native_artifacts_check.py)
executes a binary before and after editing a nested response file, checks reuse
on an unchanged invocation, and checks the emitted files after a public rename.
Linux testing exposed a separate GNU linker depfile bug for paths containing
spaces. With the [linker fix](https://github.com/vive-code-lang/vive/commit/444d6beb3),
the three integration cases passed with GCC and Clang using GNU ld, Clang
using LLD, and Apple Clang. The seven object-input unit cases passed on both hosts.

## Peak compiler memory

Each procedure projects many host fields, reads the final projection, then
calls a foreign function. The control declares the callback preserving. The
other binding requires lifetime analysis. Values are median peak compiler RSS
in MiB from three alternating pairs of fresh `nativeC export-many` processes.

| Projections | Original, preserving | Original, invalidating | Integrated, preserving | Integrated, invalidating |
| ---: | ---: | ---: | ---: | ---: |
| 1,024 | 54.9 | 74.8 | 54.6 | 55.0 |
| 2,048 | 58.4 | 122.5 | 58.3 | 58.6 |
| 4,096 | 66.2 | 258.8 | 66.2 | 66.4 |

The analysis tracks host formals and observed slots, sharing unchanged entries
between instructions. This probe isolates dead projections. Joins and calls
can still visit the set of tracked loans.

## Frontend latency

The in-process clock measures source loading and lowering on the frozen
`979bca524` inputs. Each cell is a median in milliseconds from 12 alternating
pairs after warmup. Each process measures five loads. All nine medians
increased. The largest relative increase was Vorbis, about 54 µs, and the
largest absolute increase was about 541 µs for 256 imports.

| Input | Original | Integrated |
| --- | ---: | ---: |
| AAC | 4.476 | 4.563 |
| Vorbis | 0.494 | 0.548 |
| B-tree | 11.871 | 12.021 |
| 16 imports | 0.978 | 0.983 |
| 64 imports | 3.489 | 3.574 |
| 256 imports | 13.324 | 13.865 |
| 128 private helpers | 1.276 | 1.295 |
| 512 private helpers | 4.581 | 4.744 |
| 1,024 private helpers | 9.080 | 9.508 |

To repeat the two probes, build `nativeC` and `surfaceFrontendClock` with
Lake in each revision's `core/`. Set `before` and `after` to their respective
`core/.lake/build/bin` directories and `frozen` to a checkout of `979bca524`.

```sh
study=benchmarks/studies/core/surface_frontend_cutover
python3 "$study/host_projection_memory.py" "$before/nativeC"
python3 "$study/host_projection_memory.py" "$after/nativeC"
python3 "$study/interfaces.py" load "$before/surfaceFrontendClock" "$after/surfaceFrontendClock" "$frozen"
```
