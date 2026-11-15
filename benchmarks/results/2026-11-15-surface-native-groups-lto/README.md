# Full LTO for published Surface export groups

Keep the current native publisher defaults. An application can already pass full LTO to its C compiler through `CC`. A new public switch would expose a choice that depended on the compiler, input size, entry point and whether the caller was starting up or already hot. These two workloads do not justify that interface.

Both complete campaigns used Vive `57bc34d35` on a dedicated 86-CPU Xeon Platinum 8573C allocation. The controller and its children were pinned to CPU 16; its SMT sibling 17 had no study worker. The host ran Ubuntu 24.04, glibc 2.39, GNU ld 2.42, GCC 13.3.0 and Clang 18.1.3. Each seed shuffled nine build pairs and 21 startup or workload pairs per setting. Each campaign completed all eight combinations of publisher, optimization level and input family. Both exited 0. [Study, held-out inputs and replay commands](../../studies/surface/native_groups_lto/README.md)

## Runtime

Medians are nanoseconds per public call. A value below 1 in a ratio column favors LTO. The ratios and their 95% sign-test intervals use paired observations; they can differ slightly from ratios of the two marginal medians.

| O2 workload and clock | Seed A stock → LTO | A ratio [95%] | Seed B stock → LTO | B ratio [95%] |
| --- | ---: | ---: | ---: | ---: |
| GCC 1,024-word search, repeated | 12.104 → 11.686 | .963 [.955, .977] | 12.116 → 11.690 | .969 [.959, .978] |
| Clang 1,024-word search, repeated | 10.366 → 11.644 | 1.120 [1.116, 1.126] | 10.379 → 11.618 | 1.119 [1.116, 1.122] |
| GCC 16,384-word search, repeated | 43.033 → 43.322 | 1.008 [1.003, 1.011] | 43.060 → 43.361 | 1.008 [1.005, 1.012] |
| Clang 16,384-word search, repeated | 42.378 → 42.474 | 1.001 [1.000, 1.009] | 42.417 → 42.561 | 1.003 [.999, 1.007] |
| GCC held-out AV1 window, first input | 9.232 → 9.703 | 1.050 [1.039, 1.083] | 9.152 → 9.757 | 1.059 [1.043, 1.083] |
| GCC held-out AV1 window, repeated | 6.289 → 5.602 | .896 [.872, .916] | 6.326 → 5.623 | .886 [.878, .912] |
| GCC held-out AV1 pointer, repeated | 5.367 → 5.397 | 1.006 [.985, 1.026] | 5.401 → 5.405 | 1.000 [.975, 1.016] |

The two search tables use the same three checked exports and the same query generator. Full LTO shortened Clang’s `vive_lower` and `vive_upper` emitted functions from 159 to 144 bytes each, and `vive_bounds` from 230 to 221 bytes. Shorter code did not recover the throughput loss on the small table. The disassembly records changes in the search loop’s checks and register allocation. The measurements do not isolate the CPU mechanism.

On the three original AV1 packets, Clang O2 made repeated pointer calls 6.5% and 8.4% slower, and window calls 13.7% and 13.6% faster. The larger held-out stream largely removed both Clang differences. At Os, the 1,024-word Clang search sped up on its first input (paired ratios .895 and .889) and slowed down when repeated (1.056 and 1.061). The empty-process startup intervals included 1 in all 16 comparisons. This process clock includes fork/exec, dynamic loading, return and exit on a warm filesystem.

[All 144 observations](timings.tsv) give both absolute medians, each seed’s paired interval and timed calls per block for every first-input, repeated-work, startup, compiler/link and full-publisher comparison, including the smaller controls.

## Build and installation

The compiler/link subprocess medians increased in every comparison. GCC’s paired increases ranged from 20.6% to 31.8% and Clang’s from 11.3% to 15.6%. The full `build-lib` publisher increased 6.3–8.2% under GCC and 4.4–5.3% under Clang. All article comparisons use the actual Surface publisher. The application executable, generated C, C headers and API files matched byte for byte. Both arms exported the same public symbol names. The consumers passed nominal-error, trap, endpoint, result-digest and unchanged-memory checks.

| Publisher / input | DSO at stock → LTO (bytes) | SDK at stock → LTO (bytes) | Installed SDK + app + host ELFs at stock → LTO (bytes) |
| --- | ---: | ---: | ---: |
| GCC media, O2 or Os | 15,192 → 15,120 | 32,867 → 32,795 | 2,442,336 → 2,442,264 |
| GCC search, O2 | 15,264 → 15,152 | 33,934 → 33,822 | 2,416,918 → 2,416,806 |
| GCC search, Os | 15,264 → 15,344 | 33,934 → 34,014 | 2,416,918 → 2,416,998 |
| Clang media, O2 or Os | 15,320 → 15,248 | 32,995 → 32,923 | 2,442,496 → 2,442,424 |
| Clang search, O2 or Os | 15,392 → 15,280 | 34,062 → 33,950 | 2,417,134 → 2,417,022 |

Each SDK includes its headers, APIs, manifest and notices. The installation counts also include the exact client, the AV1 LGPL notice when applicable, the 236,616-byte ELF loader and 2,129,424-byte libc. Inputs remain separate (1,108 and 12,062,798 serialized bytes for media; 106,512 and 229,392 bytes for search). These two applications use a host-supplied glibc installation. Builds did not copy the complete operating system.

Each arm’s consumer resolved the built DSO under `$ORIGIN/bundle`. Each DSO exported exactly its selected functions. Both stock and LTO retained the three relative relocations and four global-data relocations under each toolchain. GCC’s group DSOs had weak undefined symbols and no DT_NEEDED or version requirement. Clang linked libc and required `__cxa_finalize@GLIBC_2.2.5`. Each client also needed libc and the generated DSO. The complete consumer symbol and version lists are in the saved ELF reports.

The mutable storage-key writer was the independent original selection. Its public shipping command returned `S_EXPORT_GROUP` (exit 2) before compilation. The ordered-search plan was frozen separately before its first export. This study makes no writer, GCC 14, other-architecture, C++/Rust or whole-application throughput claim. [Original GCC 14 size-only comparison](../../../docs/research/cross-root-native-sharing.md)

## Raw evidence

The private release holds both campaigns’ individual block timings, source selections, exact public bundles, dynamic metadata and original refusal. The archive has 674 members (15,380,937 uncompressed bytes; 592,567 compressed bytes). A fresh release restore validated every member and the saved reader reproduced all 144 clock rows. [Immutable release asset](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-native-groups-lto-linux-20261115.tar.gz)

```sh
python3 scripts/artifacts.py restore surface-native-groups-lto-linux --from release
case_dir=.research-cache/evidence/pattern-in-scope/surface-native-groups-lto-linux-20261115
python3 benchmarks/studies/surface/native_groups_lto/report.py "$case_dir/qualified-4071115" "$case_dir/qualified-4071116"
```
