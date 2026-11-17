# MPEG-4 Audio Lossless Coding

The ALS decoder reads an MPEG-4 AudioSpecificConfig, assembles random-access
blocks, reconstructs each channel and writes interleaved PCM. The output can
contain integer samples or IEEE 754 single-precision samples. MPEG-4 ALS uses
the shared MPEG-4 audio configuration reader. Its samples commonly arrive in
MP4 packets. [AudioSpecificConfig](../aac/config/) · [Registered decoder](decoder/)

The decoder chooses independent, joint-stereo or multichannel prediction from
the frame header. It carries the last prediction samples into the next block.
The entropy reader supports both Rice coding and block Gilbert–Moore coding.
Floating streams reconstruct the IEEE 754 bits from their integer prediction
and a separate difference signal. [Prediction and block syntax](blocks/) ·
[Block Gilbert–Moore coding](bgmc/) · [Channel correlation and floating-point data](transform/)

Enable `--enable-libvive-als-decoder`, `--enable-libvive-als-bgmc`, and
`--enable-libvive-als-transform` in the FFmpeg build. The ABI adapters project
FFmpeg's frames, padded bit buffers, allocations and diagnostics. Surface owns
the allocation sizes, failure paths, decoder state and per-packet work.

Run `make SAMPLES=/path/to/fate/samples fate-als` in the configured FFmpeg
tree. To compare public stream metadata, decoded PCM, frame checksums and
strict CRC behavior against the stock build, use the decoder check.

```sh
python3 ports/ffmpeg/als/decoder/check.py --stock /tmp/stock \
  --checked /tmp/checked --samples /path/to/fate/samples
```

Floating-point streams can use different channel field and dictionary
codeword orders. The decoder distinguishes them from their coded data and
retains the selected order. The reference tests encode original PCM with
RM23 and verify the older 192 kHz file against its embedded PCM checksum.
[Floating-point reader and reference controls](transform/README.md)

The code derived from FFmpeg's ALS decoder retains its LGPL-2.1-or-later terms.
[FFmpeg licensing](../../../docs/licensing.md)
