# Fixed-width fields in either byte order

A Core program can read a big-endian integer from an unaligned byte view with `bytes.read word src offset u32be ?`. The compiler now emits a fixed-size `memcpy` into a host word when the size is 16, 32 or 64 bits. It swaps the word if the field and host have opposite byte orders and the compiler supports a swap builtin. Stores use the same conversion in reverse. One-byte and three-byte fields use their exact byte lanes. Unknown host byte order and unavailable swap builtins also use the lane implementation when necessary.

The original range and value checks run before the memory operation. A short read leaves the result untouched. A store refuses an unrepresentable value, and a later refusal preserves earlier writes. The copy touches exactly the field width and accepts an ordinary unaligned byte view. [Field lowering](../../../Vive/Core/CByteIO.lean) · [Host conversion](../../../runtime/vive_words.h)

## Measured code

The FFmpeg port reads the PNG signature, chunk fields, CRC and image dimensions from byte views. On x86-64, Clang 18 previously assembled some big-endian fields from individual byte loads. Giving it a single word load and a byte swap reduced the PNG header's total executable text from 1,018 to 732 bytes. GCC 13 went from 824 to 806 bytes.

Valid-header medians in nanoseconds per call across three entry placements were as follows.

| C toolchain | Prior Vive | New Vive | Rust | C++ | Paired new/prior median |
| --- | ---: | ---: | ---: | ---: | ---: |
| Clang 18 | 27.77–27.95 | 17.33–17.46 | 19.14–19.29 | 21.98–22.03 | 0.627–0.629 |
| GCC 13 | 27.49–27.64 | 27.35–27.79 | 20.36–20.50 | 22.33–22.55 | 0.995–1.004 |

Clang also improved on invalid, truncated and mixed PNG inputs. All 12 of its PNG paired interquartile ranges fell below one. The truncated inputs still took 4.46–5.39 ns with Vive, versus 4.31–4.40 ns with Rust and 3.72–4.03 ns with C++. All 33 GCC ranges and the remaining 21 Clang ranges included one. Across both toolchains, 24 individual medians were slower and 14 matched cells changed direction between toolchains. The WAV and MD5 controls used the same sources in both arms. [All 66 cells](cells.tsv) · [Entry addresses and text sizes](layout.tsv)

These are direct exports called through their checked C ABI. The four arms used matched observable behavior and distinct Vive, Rust and C++ source implementations. Each toolchain had 33 combinations of export, input shape and entry position. Each cell ran every four-arm order twice. Each timed child made 1,048,576 calls over a bank of 256 inputs and checked its result digest. All 12,672 timed children and 264 warmups completed. The timed loop intervals ranged from 1.61 to 32.83 ms. The host was shared. Initial child CPU masks were 68, with its sibling reserved. Placement controlled entry addresses modulo 64.

For the first measurement the compiler emitted the host-order branches beside each field. The published version selects the same conversion in the runtime header, reducing the PNG benchmark's emitted C from 16,088 to 12,785 bytes. Separately rebuilt executables for every arm, export, placement and C toolchain matched the 72 measured executables byte for byte. The prior compiler, including range proof selection, emitted 13,388 bytes of C for the same export symbol.

## Compiler cost

Eight exports had separate comparisons for generating C, compiling that C with Clang, and compiling it with GCC. Each cell ran 18 order-balanced pairs plus one warmup pair. The geometric means of the paired median ratios were 1.0207 for Vive emission, 0.9710 for Clang and 0.9888 for GCC. Two emission interquartile ranges were above one, for the PNG header and plan. Clang compiled the emitted C for those two exports in 0.897 and 0.895 times the prior time. The table includes every case and peak RSS. These are separate process intervals. [Compiler measurements](compile-cells.tsv)

## Checks

The Core machine and an independent byte model agreed on 5,126 cases. Each native case ran at both ends of a page with inaccessible neighbors. The checks include every field width and order, unaligned offsets, unsigned extremes, refused reads/writes, full output buffers, and a successful write followed by refusal. Clang and GCC each passed 10,252 protected calls per mode with normal capability detection, hidden byte order, and disabled swap builtins. Three statically linked big-endian IBM s390x target executables passed the same protected calls under QEMU. The s390x runs tested behavior.

The sanitized stock-FFmpeg comparison covered 143 independent PNG pixel grids, 64 malformed cases, four file-policy refusals, one unsupported format and all 39 retained FATE images. MD5 matched the seven RFC vectors, 671 split updates, 35 seeded streams, eight refusals and five FLAC STREAMINFO digests. The full source comparison preserved statuses and diagnostics on 1,968 requests. Of the 551 successful emissions, 145 changed C and 406 matched byte for byte. These behavior checks and full-image comparisons were outside the direct-header timers.

From `core/`, run the following with the Core Lean toolchain on `PATH`.

```sh
lake build nativeC
python3 bench/optimizer/endian-fields/check.py --work /tmp/vive-fields/reference
python3 bench/optimizer/endian-fields/check.py --compiler .lake/build/bin/nativeC --cc clang --work /tmp/vive-fields/native
python3 bench/optimizer/endian-fields/check.py --compiler .lake/build/bin/nativeC --cc gcc --no-swap --work /tmp/vive-fields/no-swap
```

Use the existing media timing driver with two Core checkouts, `--calls 1048576 --cycles 2`, and the source fixtures from `6b0bdf00b31277f97a361679516300a5969b4975`. The native controls used Clang/Clang++ 18.1.3, GCC/G++ 13 and Rust 1.95.0 with `x86-64-v3` release code. [Timing driver and language controls](../literal-bytes/timing/measure.py)
