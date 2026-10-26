# Registered MPEG Layer III decoding

FFmpeg 8.1.1 can call four ordinary compiled Vive procedures inside its registered `mp3` fixed-point and `mp3float` decoders. The optional `--enable-libvive-mpaudio` build replaces Layer III header interpretation, side-information parsing and short-block sample reordering. On the fixed scalar implementation it also replaces antialiasing. The adapter maps checked side-information rows into FFmpeg’s existing granules and advances the codec bit reader to the first main-data byte.

FFmpeg still owns the bit reservoir, scalefactors, Huffman decoding, dequantization, stereo processing, IMDCT, synthesis and the AVFrame allocator in this checkpoint. Float antialiasing and the specialized MIPS DSP fixed implementation stay upstream. Layer I/II, ADU and MP3-on-4 retain the original implementations and were outside this run. The patch carries upstream LGPL context. The checked spectral routines and side-information tables retain their upstream notices. [License files](../upstream/licenses)

## Observed results

The paired FFmpeg builds use commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` and the ordinary Core native compiler at `e7c2ebc45bfce0c697e5b0c8776ea2830d7d6cf7`. Both passed the eight upstream MP3 FATE targets against their official float PCM references. A separate exact comparison used the seven FATE conformance streams, the FATE extra-overread stream and seven reproducible LAME 3.100 encodes covering MPEG-1, 2 and 2.5, protected and unprotected frames, mono, stereo, joint stereo, VBR and disabled reservoir.

For each input, a libavformat client passed original demuxer packets into each registered decoder with both packed and planar requests. All 60 comparisons matched on every packet position, byte count, timestamp, duration and skip/discard value, every published frame’s sample count, format, timestamp, duration and first-plane offset, and every PCM byte. The client also compared both released FFmpeg CLIs’ fixed S16LE and float F32LE PCM on all inputs. It checked the encoded input after each send, guarded every output plane and verified that every allocated plane was released. [Per-input evidence](registered-results.json)

Each layout covered 1,759 packets, 1,756 frames and 1,945,741 samples per channel. Per decoder, 1,636 packets referred back to the bit reservoir and the largest backstep was 511 bytes. The forwarding probe counted 1,759 checked header calls, 1,759 checked side-information calls and 3,681 reorder calls. These included 226 pure-short and 13 mixed-short granules. The fixed decoder entered checked antialiasing 3,681 times. The real mixed granules came from the official `si_block.bit` stream.

For `compl.bit`, the last original packet has 23 physical bytes although its header declares 192. Its complete mono side information reaches the checked decoder. Both builds publish its 1,152 samples at PTS 73,156,608 with time base 1/14,112,000. For an eight-byte truncation of a protected stereo packet, the standalone side reader refuses without touching the row buffer or either scalar result. The registered adapter recognizes a physically incomplete side before entering that reader and retains FFmpeg’s padded-input behavior. Both builds publish the same 47 samples in that control. A bad protected CRC follows the existing warn/strict settings. Free-format and invalid `big_values` packets reject in both releases.

Fifteen forced refusal configurations cover the first and later short-block reorder, fixed antialias and header/side failure or impossible extent. No failed packet published a frame or allocated an output plane. A third-packet side failure preserved the preceding two frames byte for byte. A denied host buffer published nothing. All positive comparisons, malformed inputs and injected failures were repeated with AddressSanitizer and UndefinedBehaviorSanitizer on both actual registered decoder translation units, all four generated Vive procedures, forwarding probes and the public client. The remaining linked FFmpeg libraries use their release configuration.

## Reproduce

Use the exact [pinned FFmpeg source archive](https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/239f2c733de417201d7ad3b3b8b0d9b63285b2b1), the Core compiler above and a local LAME 3.100 shared library. From the repository root, run

```sh
python3 ports/ffmpeg/mpaudio/reference.py --fetch-fate \
  --lame /path/to/libmp3lame --out .research-cache/ffmpeg/mpaudio-registered/samples
python3 ports/ffmpeg/mpaudio/build.py --mode both \
  --archive .research-cache/ffmpeg/n8.1.1.tar.gz --native-c /path/to/nativeC
python3 ports/ffmpeg/mpaudio/check.py --sanitize \
  --report ports/ffmpeg/mpaudio/registered-results.json
```

The test keeps expanded per-mode records and generated binaries under `.research-cache/ffmpeg/mpaudio-registered/`. The adapter contains no test switches. The test client replaces link symbols with forwarding wrappers that can count, refuse or modify a result for one selected original packet. [Upstream FATE definitions](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/tests/fate/mp3.mak)
