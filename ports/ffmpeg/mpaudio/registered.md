# Layer III decoder qualification history

These checkpoints describe the decoder versions that produced their linked receipts. The current module covers all three MPEG layers, their packet transports, both synthesis profiles and MP3 format I/O. [Current MPEG audio guide](README.md) · [Floating-point qualification](float/README.md)

The registered fixed and binary32 decoders share the MPEG header, ordinary packet,
ADU/MP3on4, side information, entropy and bit-reservoir paths. Both use checked
synthesis. The float DSP preserves the accumulation order selected by FFmpeg on
AArch64 and x86, including scalar, SSE2 and AVX callbacks. The receipts below
retain the scope of the original fixed-decoder comparison.
[Float DSP and build instructions](float/README.md)

## Fixed-point decoding through PCM publication

For admitted standard Layer III packets, the registered fixed decoder also calls checked source for whole-granule requantization, joint stereo, IMDCT and final synthesis.

FFmpeg supplies its exact small-magnitude, escape and IMDCT tables, the overlap and synthesis histories, and its allocated AVFrame planes. The checked requantizer consumes the signed spectrum after stock’s count1 recovery and fills all 576 spectral words. The IMDCT runs for decoded and reservoir-concealed granules. The checked synthesis writes its 32 signed samples directly into the caller’s packed or planar buffer and returns the channel’s next history offset and the shared dither residual.

For the original 15 samples, each fixed layout reached 3,681 requantizations, 143 joint-stereo calls, 3,682 IMDCTs and 66,276 synthesis slots, including one concealed granule in `extra_overread.mp3`. The three external intensity vectors reached 2,600 requantizations and IMDCTs, 1,232 stereo calls, 339,458 intensity-derived lines and 46,800 synthesis slots. The authored 8 kHz stream added 18 full granules, nine stereo calls and 324 slots. Full PCM, original packets, frame shape and timing matched pinned stock on all 76 packed/planar fixed and float comparisons. Both release builds passed the eight official FATE references. [Fixed registered receipt](registered-full-fixed-results.json)

The public client repeated the same cases with the original and hybrid release libraries and with an ASan/UBSan build of the registered decoder translation units, checked procedures and guards. Forced requantization, stereo and IMDCT failures included the first naturally concealed granule. A synthesis refusal at slot one or three and impossible offset/dither results all published zero samples and released every plane already allocated by FFmpeg. A third-packet late synthesis refusal preserved the preceding frames and all their PCM. No timing was collected.

The native FFmpeg decoder still selects and switches its reservoir views, owns CRC policy, allocates the output frame and advances public packet timing. The original padded bit reader supplies a genuinely incomplete signed symbol. Physically incomplete side information retains the original whole-frame path. `mp3float` uses checked header/side data, signed Huffman and scalefactor reads, exponents and bytewise reordering, with its numeric sample-domain stages still upstream. The registered tests used little-endian arm64. The underlying fixed procedures also have independent big-endian input tests. [Fixed numeric sources](synthesis.md)

## Signed Huffman values and exponents

At `05ab5151d91d6bbf00dd2b7eaf40cbf377d11bf1`, registered `mp3` and `mp3float` used ordinary checked source to obtain both signed coefficients in each big-values pair, or all four signed coefficients for a count1 symbol. The operation consumes the entire codeword, including its linbits and signs, and returns the new cursor. Checked scalefactor expansion also produces all 576 signed 16-bit exponents before requantization. FFmpeg retains its numeric requantization tables and operations, reservoir transitions, stereo, IMDCT and synthesis in this checkpoint.

The original 15 files exercise 330,098 pairs and 113,819 quads per decoder and layout. Every one of these complete symbols reaches the checked signed reader, including all three physically near-end symbols from the prefix checkpoint. All 3,681 decoded granules receive checked exponents. Both release FFmpeg CLIs, all four public packed/planar AVCodec layouts, and both instrumented registered decoder translation units continue to produce stock’s exact PCM, frame and packet metadata. The eight official FATE targets pass in both release builds. [Signed registration receipt](registered-signed-results.json)

A separate cohort uses three published minimp3 conformance inputs at revision `ea99364f61c14656440e8d77e9c233ccf3124633`. Two MPEG-2 streams exercise 768 and 212 right-channel intensity scalefactor granules. The MPEG-1 `l3-he_mode.bit` stream switches between mono and stereo, so the public AVCodec delivers each frame’s native channel count while the CLI normalizes its output to the initial mono layout. The stock/hybrid API outputs match each other, as do the stock/hybrid CLI outputs. The source recipe downloads the encoded vectors into the ignored cache. [Upstream vector directory](https://github.com/lieff/minimp3/tree/ea99364f61c14656440e8d77e9c233ccf3124633/vectors)

A classified read distinguishes a physically incomplete symbol from a decoder error. A true incomplete result preserves the start cursor and contains zero lanes, selecting the original padded reader for that one symbol. A checked false or impossible result terminates the frame. Shortening an actual 417-byte protected LAME packet to 50 bytes exercised one incomplete quad and reproduced stock’s 47 output samples. The 68-byte control also reproduced stock and kept every attempted symbol checked. The separate pure stock observer records the signed values, including those that stock removes after a count1 rewind. [Stock coefficient observer](registered_quantized.md)

## Registered scalefactors and Huffman prefixes

At `524b384bf10f9ea8c08067dbd946a468c1e9ab7f` the adapter also reads Layer III scalefactors and resolves the Huffman prefix in each nonzero pair or count1 codebook. The checked result gives the two magnitude nibbles or the four-value presence mask. FFmpeg still consumes the sign and linbits extensions, applies dequantization, switches reservoir views, processes stereo, runs IMDCT and synthesizes PCM.

Both builds pass the eight official MP3 FATE tests. The 15 real files reproduce the first checkpoint’s exact 60 packed/planar AVCodec and PCM comparisons, including both sanitized registered translation units and all seven generated procedures. Per decoder and layout, 3,681 checked scalefactor reads consume 94,580 bits. The same original packets give 330,096 checked pair prefixes and 113,818 count1 prefixes, covering all 29 nonzero pair codebooks and both count1 codebooks. The official terminal 23-byte packet in `compl.bit` still publishes its final frame. [Registered scalefactor and Huffman receipt](registered-layer3-results.json)

FFmpeg can start a prefix just before it switches reservoir views, then finish it in their overlapping physical bytes. It also permits one prefix to run past the declared granule end before rewinding. The checked adapter bounds this lookahead by the physical span and by the longest possible prefix, 19 bits for pairs or 6 for count1. When fewer physical bits than that maximum remain at the start of a symbol, it selects the original bit reader before seeking a checked result. On the 15 real streams this happened three times, all in the protected MPEG-2 mono file with its reservoir disabled. Two used book 16 and one used book 32. The eligible zero books still use FFmpeg’s existing bulk zero fill.

The strict standalone scalefactor reader checks each granule’s declared budget and physical bytes. The decoder uses a checked bit-count query to recognize upstream’s permissive treatment of damaged granules before choosing a reader. The 15 real files need no scalefactor fallback. Changing a protected LAME granule’s 613-bit declaration to 0 or 3,799 preserved stock’s 47 samples with one or three native scalefactor parses, respectively. Changing it to 614 exercised the prefix lookahead and rewind with all four scalefactor parses checked. A separate authored nine-frame stream covers LSF right-channel intensity scalefactors for all three intensity classes in long, short and mixed blocks. The receipt lists it separately from the 15 real encoder/FATE files.

Eighteen additional injected planner, scalefactor and prefix failure configurations exercise both decoders, including impossible output counts and symbols. Each accepted operation ran once at the failure site. Both release and sanitized public clients observed no frame, PCM or allocator publication for the offending packet. The first checkpoint’s checks for CRC policy, physical truncation, prior frames and output ownership also passed.

## First registered checkpoint

At `78bab5fbbc8f24fb7b64ce4ca169014918df2c38`, FFmpeg 8.1.1 called four ordinary compiled Vive procedures inside its registered `mp3` fixed-point and `mp3float` decoders. The optional `--enable-libvive-mpaudio` build replaces Layer III header interpretation, side-information parsing and short-block sample reordering. On the fixed scalar implementation it also replaces antialiasing. The adapter maps checked side-information rows into FFmpeg’s existing granules and advances the codec bit reader to the first main-data byte.

FFmpeg still owns the bit reservoir, scalefactors, Huffman decoding, dequantization, stereo processing, IMDCT, synthesis and the AVFrame allocator in this checkpoint. Float antialiasing and the specialized MIPS DSP fixed implementation stay upstream. Layer I/II, ADU and MP3-on-4 retain the original implementations and were outside this run. The patch carries upstream LGPL context. The checked spectral routines and side-information tables retain their upstream notices. [License files](../upstream/licenses)

## Observed results

The paired FFmpeg builds use commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` and the ordinary Core native compiler at `e7c2ebc45bfce0c697e5b0c8776ea2830d7d6cf7`. Both passed the eight upstream MP3 FATE targets against their official float PCM references. A separate exact comparison used the seven FATE conformance streams, the FATE extra-overread stream and seven reproducible LAME 3.100 encodes covering MPEG-1, 2 and 2.5, protected and unprotected frames, mono, stereo, joint stereo, VBR and disabled reservoir.

For each input, a libavformat client passed original demuxer packets into each registered decoder with both packed and planar requests. All 60 comparisons matched on every packet position, byte count, timestamp, duration and skip/discard value, every published frame’s sample count, format, timestamp, duration and first-plane offset, and every PCM byte. The client also compared both released FFmpeg CLIs’ fixed S16LE and float F32LE PCM on all inputs. It checked the encoded input after each send, guarded every output plane and verified that every allocated plane was released. [Per-input evidence](registered-results.json)

Each layout covered 1,759 packets, 1,756 frames and 1,945,741 samples per channel. Per decoder, 1,636 packets referred back to the bit reservoir and the largest backstep was 511 bytes. The forwarding probe counted 1,759 checked header calls, 1,759 checked side-information calls and 3,681 reorder calls. These included 226 pure-short and 13 mixed-short granules. The fixed decoder entered checked antialiasing 3,681 times. The real mixed granules came from the official `si_block.bit` stream.

For `compl.bit`, the last original packet has 23 physical bytes although its header declares 192. Its complete mono side information reaches the checked decoder. Both builds publish its 1,152 samples at PTS 73,156,608 with time base 1/14,112,000. For an eight-byte truncation of a protected stereo packet, the standalone side reader refuses without touching the row buffer or either scalar result. The registered adapter recognizes a physically incomplete side before entering that reader and retains FFmpeg’s padded-input behavior. Both builds publish the same 47 samples in that control. A bad protected CRC follows the existing warn/strict settings. Free-format and invalid `big_values` packets reject in both releases.

Fifteen forced refusal configurations cover the first and later short-block reorder, fixed antialias and header/side failure or impossible extent. No failed packet published a frame or allocated an output plane. A third-packet side failure preserved the preceding two frames byte for byte. A denied host buffer published nothing. All positive comparisons, malformed inputs and injected failures were repeated with AddressSanitizer and UndefinedBehaviorSanitizer on both actual registered decoder translation units, all four generated Vive procedures, forwarding probes and the public client. The remaining linked FFmpeg libraries use their release configuration.

## Reproduce

Use the exact [pinned FFmpeg source archive](https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/239f2c733de417201d7ad3b3b8b0d9b63285b2b1), the Core compiler above and a local LAME 3.100 shared library. From the repository root at the current fixed sample-output checkpoint, run

```sh
python3 ports/ffmpeg/mpaudio/reference.py --fetch-fate --fetch-minimp3 \
  --lame /path/to/libmp3lame --out .research-cache/ffmpeg/mpaudio-registered/samples
python3 ports/ffmpeg/mpaudio/build.py --mode both \
  --archive .research-cache/ffmpeg/n8.1.1.tar.gz --native-c /path/to/nativeC
python3 ports/ffmpeg/mpaudio/check.py --sanitize \
  --report ports/ffmpeg/mpaudio/registered-full-fixed-results.json
```

The current build uses `.research-cache/ffmpeg/mpaudio-registered/full-fixed/`. The signed-component run at `05ab515` uses `signed/`. The archived prefix run uses `layer3/` at `524b384b`. Reproduce it or the first four-stage receipt at `78bab5fb` from its own Git revision and report path. The adapter contains no test switches. The test client replaces link symbols with forwarding wrappers that can count, refuse or modify a result for one selected original packet. [Upstream FATE definitions](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/tests/fate/mp3.mak)
