# Whole Surface fixture executables

The four selectors rebuild 22 historical source editions, lower each admitted Surface client with its original Core issuer, and run the original executable against its original expected results. Each toolchain passed 172 clients at O0, O2 and with AddressSanitizer and UndefinedBehaviorSanitizer. The measured product includes the generated C, host and linked runtime.

| Source family | Editions | Normal selector |
| --- | ---: | --- |
| Conversion range guards | 2 | `surface-conversion-guard-elf` |
| Temporary words | 7 | `surface-temporary-word-elf` |
| Lazy scalar locals | 8 | `surface-lazy-local-elf` |
| Output slot budgets | 5 | `surface-output-slot-elf` |

With the original Arch Clang 18.1.8, GNU ld 2.43 and glibc 2.40, all 516 linked `.text` extents and all 344 O0/O2 whole-file lengths reproduce the original measurements. Sixteen of the 172 sanitized ELF file lengths also match. Changing only the build directory for eight temporary-word clients changed all eight sanitized file lengths. For the shared interleaved client, the executable grew by 104 bytes, its `.text` stayed at 1,266,193 bytes, and the directory name appeared in `.rodata`. The directory change also enlarged the debug string and line-string sections. Ubuntu Clang 18.1.3 passed the same 516 executable checks with different whole-file and text lengths.

All 172 emitted C lengths match the originals on both toolchains. The temporary source view makes a relative import of the provider 37 bytes longer in 118 checked Core files. The other 54 retain their original lengths. Eleven Surface revisions use two distinct Core compiler source trees, built here at `8fa988b96` and `11bdac21b`. Each historical Surface and runtime source is checked out at its own recorded revision.

The normal selector runs the first edition in its family. Pass `--case NAME` to select an edition, or `--original` for the full family. The executable requires Linux, Lean 4.19, `clang-18` and its matching compiler-rt sanitizer libraries.

```sh
./benchmarks/bench study surface-temporary-word-elf --case consumed-err
./benchmarks/bench study surface-output-slot-elf --original --jobs 2
```

[Original and fresh extents for every executable, with the matched directory control](evidence/surface/linked-fixtures.json.gz)
