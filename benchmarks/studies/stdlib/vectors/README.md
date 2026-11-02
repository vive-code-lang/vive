# String append in two link layouts

`vectors-octet-append-layouts` measures the append and the public length/capacity reads. Every invocation constructs fresh source and destination owners before the marker, then compares all output bytes, the poison suffix and the original input. It also checks refusal of a range that ends one byte past the source. The Clang++ control calls GNU `std::string::append` and checks whether the destination moved when it outgrew its capacity. [Original octet study](../../../../core/bench/owned-octets/README.md)

| Input | Copied bytes | Final length | Final capacity |
| --- | ---: | ---: | ---: |
| Aligned, reserved or growing | 65,536 | 65,536 | 65,536 |
| Shifted, reserved | 65,534 | 65,537 | 65,539 |
| Shifted, growing | 65,534 | 65,537 | 65,537 |

Each checked arm loads its original source modules from Git. The packed parent runs with its original byte-vector implementation. The prototype uses `954e6dd43` and the public contiguous string uses `a669c13c`. The original packed timing revision `73d7c7866` changed one file. The runner applies that original Git diff to its public parent `258b54e55`, recovering the independent source spans used for the shifted copy. The fresh Clang++ control uses the real GNU string operation and records the compiler and library versions. The original Clang++ 18.1.3 executable remains a historical product. [Recovered packed append change](packed-append.patch)

The runner links driver, clock and kernel in both orders. It reads the final symbol addresses and checks that the clock and kernel reverse order for every arm. Eight counterbalanced blocks compare the same four owners in each layout. The JSON separates marked nanoseconds per append from whole-process wall and CPU time. [Clock-first and kernel-first protocol](../../../../core/bench/hash-storage/region/measure.py)

    ./benchmarks/bench study vectors-octet-append-layouts --check-only
    ./benchmarks/bench study vectors-octet-append-layouts --cpu 36 --x86-64-v3 --out /tmp/vive-string-layouts

Use `--core PATH` to select a built issuer. macOS uses Clang++ with GNU libstdc++ so its public capacities match the original Linux control. Supply `--gnu-cxx PATH` when the GNU driver is outside the normal search path. The check-only mode disables both the marked clock and process sampling.

## Original append clocks

The `original` subcommand rebuilds the four original library and compiler pairs. The unpatched packed parent uses `258b54e55/58ab612ed`, the word-copy change uses `73d7c7866/58ab612ed`, the contiguous `OctetText` prototype uses `954e6dd43/22cb32b56`, and the public contiguous `Utf8String` uses `a669c13cd/e1b33184b`. All four freshly issued C units match the originals byte for byte. This protocol links the driver, clock and kernel in that order, adding a 211-byte padding object before the kernel for its second placement. It checks every output byte and the untouched suffix outside the interval. A separate control counts one marker and records the GNU string's initial and final capacity. [Original marker](append_history/clock.c) [Original Clang++ control](append_history/append.cc)

```sh
export CC=clang-18 CXX=clang++-18 VIVE_OCTET_APPEND_CACHE=/tmp/vive-original-append
./benchmarks/bench study vectors-octet-append-layouts original --regrade-only
./benchmarks/bench study vectors-octet-append-layouts original packed-parent --input unaligned-reserved
./benchmarks/bench study vectors-octet-append-layouts original OctetText --all --calls 8
./benchmarks/bench study vectors-octet-append-layouts original Utf8String-octets --all --original-order --batch-divisor 4
```

Use Linux, Lean 4.19.0 and GNU libstdc++ for the original products. Each stage has four 64 KiB inputs and two placements. `--original-order` restores its eight accepted block orders and calls per child. `--cpu N --sibling M --min-cpu-wall .98` applies the original whole-child admission on a reserved physical core. The short default runs the shifted, reserved input.

On the Xeon Platinum 8573C, the first packed clock build took 111.5 s, including its Lean compiler. Cached representative commands took about 0.15 s. The unpatched packed string took 1.09–1.20× Clang++ on shifted appends in two fresh schedules. Both contiguous implementations took less marked time than Clang++ across the four inputs. The native octet cases separately include owner preparation and output validation in the complete call. [All 32 historical comparisons and fresh schedules](append_history/qualification.json) [Issue #137](https://github.com/vive-code-lang/vive/issues/137)

The unpatched packed parent also runs through the two frozen unification issuers. In six balanced orders against the same Clang++ control, post/pre medians ranged from 0.97× to 1.01× across both seeds and all eight input/layout cells. These comparisons use the reversed layouts from the default receiver. [Matched issuer results](append_history/qualification.json)
