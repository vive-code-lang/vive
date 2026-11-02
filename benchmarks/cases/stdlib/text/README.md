# Prepared text operations

These six kernels exercise a single operation on a prepared string, byte view or UTF-16 input. The driver checks the returned scalar, digest, or complete destination frame before and after each measured batch. The measured clock begins inside each implementation after input construction. Copies and growing edits include the output allocation or resize. String destruction and independent output checks follow the clock.

| Kernel | Original operations and inputs |
| --- | --- |
| `std_text_ascii_case` | In-place and allocating upper/lower conversions, on lowercase, uppercase, mixed ASCII, mixed Unicode and accented text. Each runs at 17, 4,096 and 65,536 bytes. |
| `std_text_ascii_query` | Borrowed ASCII classification and equality ignoring ASCII case, including folded matches and first/last ASCII and non-ASCII differences. Each runs at 17, 4,096 and 65,536 bytes. |
| `std_text_utf8_indexed` | Insert, remove or erase a scalar at the front, middle or tail of `A¢中🙂`. Insertions run with exact capacity or 16 spare bytes. Original destinations have 10, 330 or 40,960 bytes. |
| `std_text_utf8_range` | Insert or replace a borrowed donor substring. Eight edits distinguish tail growth, shrink, equal-length replacement, insertion position and capacity. Original destinations have 30, 4,100 or 65,540 bytes. |
| `std_text_utf16_conversion` | Strict and lossy decoding plus borrowed UTF-16 encoding, with ASCII, BMP, surrogate-pair and unpaired-tail inputs at 64, 4,096 and 65,536 code units. The decode clock includes the output string. The encoding clock includes the original fold over every yielded code unit. |
| `std_text_utf8_whitespace` | Forward, reverse and alternating ASCII/Unicode word and line traversal, plus trim-start, trim-end and whole trim. The original interior views target 8,192, 32,768 or 65,536 bytes. Each operation also has a 128-byte case. Full pattern repeats preserve character boundaries. |

Run a single shape, then use its built products to inspect the measured allocation and instruction events. The Linux counter study uses separate allocator and Callgrind processes. Its x86 instruction build uses the original x86-64-v3 target so Valgrind can execute the SIMD code.

```sh
./benchmarks/bench run std-text-utf8-range-insert-front-spare-4100 \
  --before /path/to/pre-unification-vive --after /path/to/post-unification-vive --quick --out /tmp/text-build
./benchmarks/bench study stdlib-text-marked-counters --built /tmp/text-build \
  std-text-utf8-range-insert-front-spare-4100 --out /tmp/text-events.json
./benchmarks/bench list 'std-text-*'
```

The ASCII and owned edit clients use the required procedures from the retained stdlib release at `f97e4043`. The ASCII case release is `ab872b317`. The UTF-16 receiver reuses the checked buyer, UTF-16 unit and encoder fixture from `std_primitive_utf16` and links the original scalar encoding and reserve procedures. The traversal receiver uses the maintained `core/bench/utf8-mutate/ascii_region.vive` and its existing independent C++ and Rust controls. The benchmark-local modules contain the required historical declarations so a fresh checkout can compile both Vive arms.

The range driver preserves the original donor bytes, borrowed interval, destination outcome and unwritten trailing sentinel. Large Linux destinations also check the original exact-capacity or geometric-growth result. Small C++ strings may use inline storage. C++ ASCII conversion uses byte arithmetic and `std::transform`. Its UTF-16 control uses ICU scalar macros with `std::u16string` and `std::string`. The Rust controls use standard `String` and `str` operations.
