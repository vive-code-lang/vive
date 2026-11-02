# String append in two link layouts

`vectors-octet-append-layouts` measures the append and the public length/capacity reads. Every invocation constructs fresh source and destination owners before the marker, then compares all output bytes, the poison suffix and the original input. It also checks refusal of a range that ends one byte past the source. The Clang++ control calls GNU `std::string::append` and checks whether the destination moved when it outgrew its capacity. [Original octet study](../../../../core/bench/owned-octets/README.md)

| Input | Copied bytes | Final length | Final capacity |
| --- | ---: | ---: | ---: |
| Aligned, reserved or growing | 65,536 | 65,536 | 65,536 |
| Shifted, reserved | 65,534 | 65,537 | 65,539 |
| Shifted, growing | 65,534 | 65,537 | 65,537 |

Each checked arm loads its original source modules from Git. The prototype uses `954e6dd43` and the public contiguous string uses `a669c13c`. The original packed timing revision `73d7c7866` changed one file. The runner applies that original Git diff to its public parent `258b54e55`, recovering the independent source spans used for the shifted copy. The fresh Clang++ control uses the real GNU string operation and records the compiler and library versions. The original Clang++ 18.1.3 executable remains a historical product. [Recovered packed append change](packed-append.patch)

The runner links driver, clock and kernel in both orders. It reads the final symbol addresses and checks that the clock and kernel reverse order for every arm. Eight counterbalanced blocks compare the same four owners in each layout. The JSON separates marked nanoseconds per append from whole-process wall and CPU time. [Clock-first and kernel-first protocol](../../../../core/bench/hash-storage/region/measure.py)

    ./benchmarks/bench study vectors-octet-append-layouts --check-only
    ./benchmarks/bench study vectors-octet-append-layouts --cpu 36 --x86-64-v3 --out /tmp/vive-string-layouts

Use `--core PATH` to select a built issuer. macOS uses Clang++ with GNU libstdc++ so its public capacities match the original Linux control. Supply `--gnu-cxx PATH` when the GNU driver is outside the normal search path. The check-only mode disables both the marked clock and process sampling.
