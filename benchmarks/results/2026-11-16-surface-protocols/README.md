# Shared Surface signatures, call frames and byte writers

The 682 production modules use **732,812 eligible tokens** at `e5f851343`, compared with 846,883 in Core. This gives 1.156× for the full corpus. The [counter](../../../surface/design/token-syntax/count.py) excludes comments and the literal bodies of the same 27 fixed tables from both arms. Protocol strings and their library helpers are included.

| Module group | Files | Core | Surface |
| --- | ---: | ---: | ---: |
| Stdlib | 136 | 194,810 | 163,703 |
| DefraDB | 139 | 125,247 | 111,606 |
| FFmpeg | 407 | 526,826 | 457,503 |

The frontend expanded 449 repeated operation sequences in 204 files, 1,686 same-named call argument ranges in 283 files, and module-local signature types in 316 files. At each step, both forms produced identical procedure headers, local declarations and instruction operands for every affected file. Locations were excluded from this comparison. Four protocol text tables produced identical generated C across their ten exported procedure consumers. All 682 roots passed admission, including both transfer experiments with their providers.

## Native runtime

The 36 generated worker translation units for the 117 existing benchmark cases match the [previously timed revision](../2026-11-16-logical-surface/README.md) byte for byte. Separate paired native timings cover changed FFmpeg and DefraDB writers and image probes. Both arms used the same Clang on each host. Each writer measurement contains 24 interleaved pairs of processes and 262,144 invocations per process. Ratios are median migrated time divided by baseline time. The mixed input includes short destinations.

| Worker | M5 complete | M5 mixed | Xeon complete | Xeon mixed |
| --- | ---: | ---: | ---: | ---: |
| HTTP response header | 0.540 | 0.550 | 0.586 | 0.602 |
| Y4M stream header | 0.776 | 0.796 | 0.991 | 0.998 |
| Y4M color range | 0.705 | 0.782 | 0.906 | 0.933 |
| Y4M frame marker | 1.003 | 0.992 | 1.006 | 1.000 |
| Signed decimal | 1.038 | 1.018 | 1.004 | 0.995 |

The two signed-decimal workers also compile to byte-identical M5 assembly when compiled separately. Paired writer checks matched emitted bytes, canaries, success or refusal and the public result across 49,420 calls. The HTTP comparison covers a short buffer after a partial status write and a nonempty 204 response. All 25 image probes matched on 52,200 inputs and logical lengths. The two DPX runtime ratios were 1.031 and 0.955 on M5, and 0.916 and 1.013 on Xeon. SVG gave 0.971 and 0.992 on M5, and 0.996 and 1.009 on Xeon. GEM and XWD retained their earlier implementations after alternative lowerings regressed on Xeon.

## Compiler and rebuild time

Twelve interleaved M5 trials measured Core and Surface in fresh compiler processes. B-tree checking took 46.0 and 54.1 ms respectively. QOI C export took 31.7 and 33.3 ms. Uvarint C export took 26.7 and 27.2 ms. These measurements include process startup.

Ten paired M5 builds timed a package exporting the production uvarint decoder and DocID validator. Cold builds took 337.5 ms in Core and 351.3 ms in Surface. No-op builds took 187.3 and 194.5 ms. After editing the decoder's bias, rebuilds took 308.8 and 310.6 ms. Each edited build rechecked only the decoder, and the native caller observed the new value. These results describe this two-export package.

Restore the generated workers, timing drivers, raw paired samples and per-file counts with `python3 scripts/artifacts.py restore logical-surface-protocols-20261116 --from release`. In the restored `writers/` and `probes/` directories, `python3 run.py` rebuilds and times both arms with Clang.
