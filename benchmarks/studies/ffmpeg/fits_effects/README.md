# FITS row parameters and effects on refusal

This receiver reissues the original signed-16 FITS row and four variants with Core issuer `27ee0da8`. It measures generated C, relocatable object, instruction and constant bytes, retains the relocation records, and runs the original floating-point witnesses. The separate R56–58 study clocks the registered FFmpeg codec and complete commands. [Registered FITS study](../reservation_products/image_rows/fits-signed16/README.md)

Run the complete finite study on x86-64 Linux with Lean 4.19, Clang 18 and GNU binutils.

```sh
./benchmarks/bench study ffmpeg-fits-row-effects --cache /tmp/fits-replay
```

The first invocation builds the source issuer and retrieves the FFmpeg FATE `x0cj010ct_d0h.fit` primary HDU. Pass `--input /path/to/x0cj010ct_d0h.fit` to reuse the file. The image is 552,960 bytes and the original witness takes the 524,288 bytes beginning at offset 11,520. Pass `--artifacts DIR` to retain all five emitted C units, ELF objects, section dumps and both witness transcripts. [FATE image](https://fate-suite.ffmpeg.org/fits/x0cj010ct_d0h.fit)

The fixed row is the independent reference for the scalar, parameter-record and guarded forms. All three match its complete frame bytes and exception flags under round-to-nearest, downward, upward and toward-zero, including a caller's incoming divide-by-zero flag. Each matches the fixed row in 1,248 short-buffer and exceptional-value comparisons. The eager row's counterexample uses signed big-endian input `00 01 00 03` and a two-byte destination filled with `a5 a5`. With lower bound zero and scale 2⁻¹⁷, the fixed row writes `00 00`, raises `FE_INEXACT`, then refuses. The eager row refuses immediately and preserves the destination and flags. The guarded fast path falls back to the fixed row's order of effects on a short buffer.

The compiler recipe stages its public ancestor `c9d696e4` and the original source delta needed by `nativeC`. Eight support files come from the same ancestor. Eleven support files, including the fixed row and pixel routines, come from the already published FITS study at `fa04612b`. The four alternative sources, both C witnesses and the original section comparison come from the 69-member managed group `work/2026-10-24/01a16eb3-ab62-74a2-a03f-3ed9abd3dc2b-colang/payloads/fits-and-publication-refusal-27ee0da8`. [Source roles](sources.json) · [Issuer recipe](../reservation_products/issuers/27ee0da8.json) · [Original section and witness records](evidence/original.json.gz)

## Linux reproduction

Two source builds on an Intel Xeon Platinum 8573C with Ubuntu Clang 18.1.3 reproduced each of the five original generated C units and complete relocatable objects byte-for-byte. The second used an empty cache and the normal study command. Both reproduced the complete witness transcripts and every original instruction, constant and relocation record. The Linux worker used the local image after its FATE DNS lookup timed out. A separate download from the official FATE server matched the entire image byte-for-byte. [Linux qualification](evidence/linux.json.gz) · [FFmpeg FATE image listing](https://fate-suite.ffmpeg.org/fits/)

| Row | Generated C bytes | Instruction bytes | Constant bytes | ELF object bytes |
|---|---:|---:|---:|---:|
| Fixed reference | 34,074 | 290 | 8 | 1,488 |
| Scalar parameters | 5,755 | 290 | 8 | 1,488 |
| Parameter record | 6,227 | 290 | 8 | 1,488 |
| Eager refusal | 6,415 | 240 | 8 | 1,408 |
| Guarded fallback | 8,450 | 416 | 8 | 1,632 |
