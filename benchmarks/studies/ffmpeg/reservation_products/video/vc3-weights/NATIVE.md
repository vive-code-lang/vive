# VC-3 weight scaling on M5 and Xeon

Each macroblock history contains eight quantizer values. A change calls the checked export twice, once for luma and once for chroma. A held history calls both exports once. Each call scales 64 unsigned byte weights into 64 native-endian 32-bit words. Both timed hosts use little-endian storage. The two seeds show opposite changes in the isolated kernel. [Source workload](../../../../../cases/ports/ffmpeg/video/video_vc3_weights/workload.cpp) · [Paired native reports](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/ffmpeg/vp9-vc3-native.json.gz)

| Host and compiler | Changing, after / before | Held, after / before | Changing, after / C++ |
| --- | --- | --- | --- |
| Apple M5, Apple Clang 21, `-mcpu=native` | 0.471× / 0.473× | 0.442× / 0.442× | 2.793× / 2.780× |
| Xeon Platinum 8573C, Ubuntu Clang 18, `-march=native` | 4.631× / 7.375× | 5.051× / 5.063× | 7.922× / 7.929× |

At `b5df8260`, the counted-map emitter writes each result through a `uint32_t` and `memcpy`. At `c6014b6e7`, the zero shift and zero-seeded XOR become assignments and the generated code takes the scalar control-flow path with four byte stores. Both versions retain the 64-bit mapper multiplication and its 32-bit mask. The public bound is stronger. Each weight is at most 255 and the multiplier is at most 2,047, so their product is at most 521,985. [Checked procedure](source/ports/ffmpeg/dnxhd/quant.vive) · [Counted-map emitter](https://github.com/vive-code-lang/vive/blob/b5df8260c36f9208b1617c1a51c9fc84aace0bed/core/Vive/Values/Native/CountedMap.lean) · [Existing folded-map issue](https://github.com/vive-code-lang/vive/issues/87)

The following offsets are relative to the export in the original native objects. The nonoverlapping branch is the one exercised by the timed little-endian inputs.

| Host | Before unification | After unification |
| --- | --- | --- |
| M5 | `+0xdc…+0xf0` is a six-instruction scalar loop. It executes `ldrb`, `mul w` and `str w` once per weight. | `+0x338…+0x524` is an unrolled NEON path with sixteen four-lane 32-bit multiplies and four `st4.16b` stores. |
| Xeon | `+0x2ca…+0x35f` is 28 straight-line instructions. Eight `vpmovzxbd` loads, eight `vpmulld` multiplies and eight wide stores produce 64 words. | `+0x649…+0xa5d` is 185 instructions. Sixteen `vpmovzxbq` loads and sixteen `vpmullq` multiplies feed 48 byte extractions, 32 shifts and 28 inserts before the eight wide stores. |

The Xeon function grows from 864 to 2,654 text bytes. The M5 object also contains a separate big-endian body with widening and scalar lane extraction. The timed M5 input takes the little-endian branch shown above. The compiler vendor, version and target differ between hosts. [Object counts, offsets and control medians](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/reservation_products/video/results/vc3-native-targets.json.gz)

The portable registered row objects are 271 bytes before and 352 after. Their direct AVCodec macroblock driver measured after/before at 1.991–2.004× for changing quantizers and 1.779–1.783× for held quantizers. The separate six-frame decoder pads the row section to 352 bytes and matches 6,024 function start addresses. Across four films and two seeds, its after/before ratios were 0.984–1.009×. It also compares the complete active output planes. [Direct registered rows](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/reservation_products/video/results/vc3-direct-public.json.gz) · [Fixed-address whole decoder](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/reservation_products/video/results/vc3-fixed-address-public.json.gz)

A bounded-product change can carry the 32-bit arithmetic width into the counted map while preserving the checked length, overlap, endian and refusal behavior. Both native hosts belong in the comparison because restoring the earlier C body alone also restores the M5 scalar loop. The matched C++ and Rust controls establish a faster reference on both hosts. The registered direct and fixed-address decoders distinguish a row improvement from a whole-film improvement.
