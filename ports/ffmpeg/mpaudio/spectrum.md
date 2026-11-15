# Standalone Layer III spectrum

The standalone reader takes a file or pipe and emits the 576 signed quantized frequencies for each MPEG Layer III granule and channel. It links the checked source and a C file-I/O adapter. It does not link FFmpeg.

`reservoir.vive` retains the final 511 physical main-data bytes and supplies only the suffix named by the next frame's backstep. `granule.vive` interprets side information, scalefactors and their reuse, missing-history concealment, the Huffman regions, and count1 stuffing. `spectrum.c` owns fixed-size buffers, advances the input and publishes a frame after every channel has succeeded.

On 15 real streams, every frequency matched the pinned stock decoder immediately before requantization. That is 3,682 granule/channels and 2,120,832 signed values, compared once for file input and again for pipe input in both the ordinary and ASan/UBSan builds. One genuine granule in `extra_overread.mp3` needed concealment after the first frame's missing history. The official mixed short-block sample reached a 511-byte backstep. `compl.bit`'s short final packet had sufficient physical history to recover its whole spectrum. The source did not read FFmpeg's padded bytes. A separate held writer obtained its first complete spectrum before supplying the second side header. A malformed later frame failed without publishing any of it. [Standalone results](results/spectrum.json) · [Original coefficient observer](registered_quantized.md) · [Signed codebooks and metadata](entropy.md)

```sh
python3 ports/ffmpeg/mpaudio/spectrum_check.py --native "$NATIVE_C" \
  --samples "$SAMPLES" --gold "$STOCK_OBSERVER_JSONL" --out "$WORK/spectrum"
python3 ports/ffmpeg/mpaudio/spectrum_check.py --native "$NATIVE_C" \
  --samples "$SAMPLES" --gold "$STOCK_OBSERVER_JSONL" --out "$WORK/spectrum-asan" --sanitize
```

The public native interface is `mp3_spectrum_next` in `spectrum.h`. It returns the physical offset, sample-clock PTS, visible sample range and a borrowed little-endian signed 16-bit coefficient span. The caller owns the input and reader. A failed pull preserves the previous published frame. Frequency coefficients are not PCM; the checked entropy reader ends before requantization, stereo, IMDCT and synthesis. The separately linked codec route can produce playable PCM through its registered decoder. [Hybrid media client](client.md)
