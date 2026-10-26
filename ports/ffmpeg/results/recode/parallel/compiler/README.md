# Rebuilding the two-worker command with newer Core compilers

The timing cohort used application `c2be66d` and compiler `07ba336`. We also built the application using the Core compiler from each of the three revisions below. All 44 emitted C files in each of the four profiles matched the benchmark build byte for byte. The fully linked commands matched the same-host stock corpus and passed the retained-writer, native-result and failure checks again. [Per-revision receipt](macos-arm64.json) · [Timing methodology](../c2be66d/README.md)

| Source and compiler | Change represented | Public Lean theorem declarations checked |
|---|---|---:|
| `c2be66d2fd9df4b24655e6d41ffdbdf43d6b28b3` | The two-worker release itself | 5,193 |
| `8c190fcb7a3a4d0e8a8ebe76d0dbdd15892c45ef` | The integrated release and both-host results | 5,193 |
| `f9f35e72331160b436a049ac17d3a3bb1e57fd92` | Inferred minimum word-span lengths at native entries | 5,220 |

Each run built `Vive`, `vive` and `nativeC` using Lean 4.19.0. `lake env lean Audit.lean` reported `propext`, `Quot.sound` and `Classical.choice` in the imported Core proofs. For each revision the checker admitted 139 procedures and rejected seven invalid ownership uses and six exports missing an origin grant. The media check ran the public and diagnostic clients in ordinary and ASan/UBSan builds on macOS arm64. Each client matched 90 pictures across twelve cases. Each diagnostic client passed ten failure cases and four direct-caller cases. The theorem counts describe the imported Lean models. FFmpeg, pthreads and the native adapter are exercised by the separate executable checks. [Ownership checker](../../../../recode/parallel_custody_check.py) · [Media and failure checker](../../../../recode/parallel_check.py)

To replay, build the named revision in an isolated checkout, then run the same four profile builds and corpus described in the command and oracle instructions. Point `--native-c` to that checkout’s `core/.lake/build/bin/nativeC`. The `c2be66d` source predates the portable media checker. Use the checker from `20bed964a22e4a7bc1f84328e64a8a01d709b4d4` and pass `--host-source` pointing to the selected revision’s `ports/ffmpeg` tree. On this Mac, relinking the Lean executables with `LEAN_CC=/usr/bin/clang` and the Lean distribution’s `lib` on `LIBRARY_PATH` made them loadable. All 432 recorded timing observations retain their original compiler attribution. [Four-profile builds](../../../../recode/README.md) · [Corpus and native probe arguments](../c2be66d/oracle.md)
