# Registered VP6 diagonal filtering

FFmpeg calls this filter for an 8×8 motion-compensated block. The scalar callback at revision `981a9b4175c3ac904640b250287da82d34f3d243` filters eleven source rows horizontally, stores 88 intermediate bytes, then filters vertically into eight destination rows. The previous provider at `60f60fa0338fd5413d8fdfe89f60fa219f29a527` registered the horizontal and vertical single-pass filter and kept FFmpeg C for the diagonal callback. On the Xeon, normal CPU dispatch selects the existing SSE2 diagonal implementation. Forced scalar dispatch reaches the selected checked operation. [Port and source roles](study.json) · [Original integration](source/ports/ffmpeg/vp6/models/ffmpeg.patch)

The original receipt is `work/2026-10-29/mogball-ffmpeg-ogg-demux-ffmpeg-vp6-header-f89/payloads/vp6-scalar-diagonal`. Its motion traces record the source pixels, signed pitch, weights and all 64 output bytes before and after the actual registered call. The original 36-packet prefixes contributed 2,400 alpha calls at pitch +384, 961 EA Gondor calls at −128 and 1,852 Flash calls at +128. The public capture produced the same 144 evenly sampled records byte-for-byte. Every one of the 5,213 source calls also matched an independent two-pass calculation. Both original SDKs, CPU modes and selected/previous products agreed on the operands and pixels. [Capture operator](captures.py) · [Trace hook](trace.c) · [Native corpus](../../../../../cases/ports/ffmpeg/video/video_vp6_diagonal)

The public source build uses 51 original Git inputs and the two public exporter adapters for each checked source role. It links the original clock and sealed decoder clients, the resident-packet client and the direct VP6DSP client. The five source arms are FFmpeg stock, the earlier H/V provider, the selected diagonal source under each frozen Core issuer, and an external-linkage control. The restored clock and sealed programs retain their separate Git-checkout and official-tarball SDK identities. [Original clock](original_clock.c) · [Original decoder](original_decoder.c) · [Registered DSP client](dsp.c)

| Measured operation on Xeon Platinum 8573C | Accepted groups | Child samples | Warm operation time |
| --- | ---: | ---: | ---: |
| Source-built resident packet decoder, 12 frames | 96 | 480 | 21.982 s |
| Direct registered VP6DSP callback, 144 captured blocks | 32 | 160 | 0.289 s |
| Restored original whole-decode clock, 12 frames | 128 | 256 | 1.487 s |
| Public rebuild of the original whole-decode client | 64 | 320 | 1.836 s |

Every group passed the sibling admission check. The direct callback replays each captured block 128 times per timed child. Its median selected/stock wall-time ratio was 0.470 under scalar dispatch and 1.001 under default dispatch. The resident packet timer surrounds the decode of prepared packets. The original whole-decode timer surrounds repeated original decoder calls, including tape access, frame ownership and pixel writes to the selected sink. These timers have different denominators. [Paired samples and qualifications](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/reservation_products/video/results/vp6-diagonal-products.json.gz)

The 24 restored sealed decoder profiles each passed complete-pixel and retained-frame validation. Entry-PC counts matched a separately traced 12-frame prefix. In both SDKs the original scalar body used 3,075 guest instructions per call, the selected scalar body used 2,142 and default SSE2 used 426. The public direct callback gave the same three counts. The external checked export used 2,452. These counts include work attributed to each registered callback's ELF range. [Instruction observer](observe.py) · [Target-specific native comparison](NATIVE.md)

Prepare the public products with the shared FFmpeg preparation command. Pass a previously staged source directory when building on a separate execution worker. The direct selector uses the checked-in bounded corpus.

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py stage vp6-diagonal --cache "$CACHE"
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build vp6-diagonal --cache "$CACHE" --archive "$FFMPEG_ARCHIVE" --cc clang-18 --tool before-core="$BEFORE_CORE" --tool after-core="$AFTER_CORE"
./benchmarks/bench study ffmpeg-port-vp6-diagonal --cache "$CACHE" --job dsp-scalar --rounds 2
./benchmarks/bench study ffmpeg-vp6-diagonal-dsp-instructions --cache "$CACHE" --cpu "$CPU" --artifacts "$OUT/dsp"
```

The original-decoder instruction selector profiles the prior and selected scalar callbacks on the first 12 alpha frames. Pass `--original DIR` for the restored Git SDK or `--input alpha=ALPHA.pkt` for the source-built programs. Use `--all-profiles` to profile all three films under both dispatch modes and every available product. The restored full schedule includes both original SDKs. On the Xeon Platinum 8573C, the two-profile default took 1.76 s with the restored programs and 1.51 s with the source-built programs. The full schedules took 17.40 s for 24 restored profiles and 18.12 s for 30 source-built profiles. All four quick callback profiles and their complete pixels matched the corresponding full runs. [Measured profile scopes](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/reservation_products/video/results/vp6-diagonal-profile-scopes.json.gz)

Use `--input alpha=ALPHA.pkt --input ea-second=EA.pkt --input casino-avi=CASINO.pkt` for the full public-source instruction schedule. The stock `registered dump MOVIE TAPE` operation writes the original packet format. Use `--original DIR` for the restored programs and their tapes. The guest observer requires Linux, Callgrind and the actual x86 SSE2 dispatch for its named default arm. [Public input locations](../additional.py)

A clean stage of public `0a4ac8a31` with this source manifest reproduced all 55 previously qualified input files. Five freshly linked products matched every byte of the 144 captured blocks under both CPU dispatch modes and all 12 held frames from each of the EA and alpha packet tapes. The receipt separates 51 original Git inputs from four public build-adapter inputs. [Public source and decoder qualification](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/reservation_products/video/results/vp6-diagonal-public-source.json.gz)
