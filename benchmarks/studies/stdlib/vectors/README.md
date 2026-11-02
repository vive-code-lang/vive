# String append in two link layouts

`vectors-octet-append-layouts` measures the append and the public length/capacity reads. Every invocation constructs fresh source and destination owners before the marker, then compares all output bytes, the poison suffix and the original input. It also checks refusal of a range that ends one byte past the source. The Clang++ control calls GNU `std::string::append` and checks whether the destination moved when it outgrew its capacity. [Original octet study](../../../../core/bench/owned-octets/README.md)

| Input | Copied bytes | Final length | Final capacity |
| --- | ---: | ---: | ---: |
| Aligned, reserved or growing | 65,536 | 65,536 | 65,536 |
| Shifted, reserved | 65,534 | 65,537 | 65,539 |
| Shifted, growing | 65,534 | 65,537 | 65,537 |

Each checked arm loads its original source modules from Git. The prototype and the contemporaneous packed public string use `954e6dd43`. The public contiguous string uses `a669c13c`. The earlier packed timing revision `73d7c7866` and the original Clang++ 18.1.3 executables were unavailable. The fresh comparison rebuilds the library operation and records the compiler and GNU library versions.

The runner links driver, clock and kernel in both orders. It reads the final symbol addresses and checks that the clock and kernel reverse order for every arm. Eight counterbalanced blocks compare the same four owners in each layout. The JSON separates marked nanoseconds per append from whole-process wall and CPU time. [Clock-first and kernel-first protocol](../../../../core/bench/hash-storage/region/measure.py)

    ./benchmarks/bench study vectors-octet-append-layouts --check-only
    ./benchmarks/bench study vectors-octet-append-layouts --cpu 36 --x86-64-v3 --out /tmp/vive-string-layouts

Use `--core PATH` to select a built issuer. macOS uses Clang++ with GNU libstdc++ so its public capacities match the original Linux control. Supply `--gnu-cxx PATH` when the GNU driver is outside the normal search path. The check-only mode disables both the marked clock and process sampling.
