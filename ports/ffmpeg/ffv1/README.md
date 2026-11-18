# FFV1 adaptive Rice symbols

FFmpeg’s registered FFV1 encoder and decoder use Surface for adaptive signed Golomb–Rice residuals of 1 through 19 bits. The writer returns the codeword, its bit count and the next context. The packet reader reproduces FFmpeg’s 32-bit lookahead and cursor clamp. Freestanding callers can supply an exact physical bit interval to the strict reader. [Implementation](rice.vive) · [C ABI](ffv1_rice_vive.h)

Both readers share adaptation, signed folding and context updates. The four native context fields travel in one word independent of host byte order. The registered reader borrows the bytes reached by GetBitContext, including FFmpeg’s packet padding. The strict reader refuses a truncated symbol before publishing any result. [Registration](ffv1_rice.patch) · [Context adapter](ffv1_rice_state.h)

The [range coder](../range_coder/README.md) supplies binary arithmetic coding. The [header reader](syntax/README.md) reads version, layout, quantization and probability information. The [row provider](rows/README.md) combines prediction, run coding and residuals. FFmpeg supplies its bit writer, frame storage and codec registration.

The measurements on this page describe the residual-only option at `d5ac0561a794cdd249f60d8fb02ae23b6753873d`. The [row and slice option](rows/README.md) extends that build with checked prediction, run coding and slice framing, and provides a standalone FFV1 v0 gray8 AVI codec.

## Registered evidence

The 11 Rice profiles cover 46 frames across FFV1 versions 0, 2, 3 and 4. Stock, production and an instrumented build emitted identical codec extradata, packet bytes, PTS, DTS, durations and flags. All four stock/production encoder–decoder combinations reproduced 2,121,708 independently authored pixel bytes per combination. The 439,904 packet bytes vary with the content, including duplicates, changes to alpha, high-entropy images and alternating stripes. The instrumented binary called the same compiled Vive functions 815,183 times in **each** direction, at widths 8, 9, 10, 12, 16 and 17. [Media checker](check.py) · [Raw registered results](results/registered.json)

The v4 wide-symbol cases explicitly enable remapping and fill each plane with its complete sample alphabet. The 16-bit gray and planar RGB half-float streams preserve the underlying bit patterns. Normal high-depth configurations in this pinned encoder can select the range coder even when passed `-coder rice`. Two such cases and two explicit range-coder cases covered another 24 frames, 98,548 packet bytes and 216,894 pixel bytes per cross-decode, with zero Rice calls. Seven named upstream FATE cases passed for both builds. No timing was taken.

The packet tests cut 2, 3, 8 or 63 entropy bytes from a v3 slice and repair its length field. The registered reader matches FFmpeg’s emitted frame bytes for each cut, including the damaged samples. [Packet checker](check.py)

When a two-byte cut damages a middle delta frame, the packet reader follows FFmpeg’s concealment behavior with one or two decoding threads. A later keyframe recovers the original picture. [Recovery fixture](check.py)

An experimental v2 YUV420P fixture emits six frames under both readers. FFmpeg’s final three frames differ from the authored images. The checker records that upstream behavior separately from lossless round trips. [Decoder comparison](check.py)

## Symbol and physical checks

The independent oracle compiles the complete unmodified static read/write functions extracted from the pinned FFmpeg source. It compares 9,880 adaptive symbols over widths 1–19, including 218 escape codes, 133 count halvings and 2,356 short-span or short-sink refusals. Each comparison checks the wire code, consumed length, signed value and all four context fields. Additional controls exercise the native decoder’s parameter clamp. In FFmpeg’s initial context at width one, the writer uses two suffix bits and the reader clamps to one. Native and Vive both write three bits for inputs −1 and 0, then decode 0 after consuming two. The ordinary width-one round-trip sequences start with a context whose parameter fits their alphabet. [Reference driver](stock_oracle.c) · [Symbol checker](symbols_check.py) · [Raw symbol results](results/symbols.json)

A separately linked ASan/UBSan executable uses only the generated functions and the ordinary C runtime. It accepted 1,064 exactly allocated codewords at all eight bit offsets, refused 13,232 truncated bit intervals, 1,064 missing final allocations and 1,064 short sinks, and round-tripped 2,451 adjacent symbols over 19 independent streams. On every refusal the caller’s sentinel outputs survived. The registered binaries and the independent stock functions were run without sanitizer instrumentation.

## Reproduce

The measured toolchain was Core `fc5d5d5307b5efda65744ae73528238c06740a34`, Lean 4.19.0 and Apple Clang 21.0.0 on arm64 macOS. The source archive is upstream FFmpeg 8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The build uses checked Core exports. The diagnostic relink wraps those exports under private names so it can count actual calls and force refusal. The release exports have no fault or trace environment switch. Matroska UIDs and whole-container bytes are outside the packet comparison.

```sh
python3 ports/ffmpeg/ffv1/build.py --mode both \
  --archive .research-cache/ffmpeg/n8.1.1.tar.gz \
  --native-c /path/to/fc5d5d53/core/.lake/build/bin/nativeC \
  --runtime /path/to/fc5d5d53/core/runtime
python3 ports/ffmpeg/ffv1/symbols_check.py --sanitize --report symbols.json
python3 ports/ffmpeg/ffv1/check.py --fate --report registered.json
```

The independent stock source tree and checked build can be supplied with `--stock` and `--checked`. For a combined build, apply the same optional patch, expose both headers on the include path, link `libvive_ffv1_rice.a`, and enable `--enable-libvive-ffv1-rice --enable-version3`. The linked `ffv1enc.o` imports `vive_ffv1_rice_put` and `ffv1dec.o` imports `vive_ffv1_packet_rice_get`. The patch includes LGPL-licensed FFmpeg context. [Build script](build.py) · [FFmpeg license texts](../upstream/licenses)
