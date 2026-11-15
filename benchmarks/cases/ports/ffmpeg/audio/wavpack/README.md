# WavPack residual flags

From the repository root, run `./benchmarks/bench check wavpack-sign` to check this workload or `./benchmarks/bench run wavpack-sign` to time it. Maintained shapes: `wavpack-sign`.

`wavpack-sign` replays the literal `call bits_read_le data pos 1 …` shared by three decoder sites. `wv_tail` appends a bit to a truncated binary code, `wv_midpoint` selects a half-interval in hybrid mode, and `decode_channel` reads the residual sign. The probe imports the production little-endian reader. [Decoder source](../../../../../../ports/ffmpeg/wavpack/decoder/residual.vive) · [Reader source](../../../../../../core/std/bit_reader_le.vive)

The saved one-bit-reader experiment at `5e9f4a6d` compared full programs with parent `9eaab149`. Its retained 960-observation log reported 2.9–3.0% less stereo CPU and 1.3–1.5% less hybrid CPU. Release lossy-float CPU rose 0.36% at the median. Hybrid still used 28.7–28.9% more CPU than stock Clang. Those measurements motivate isolating the read here. [One-bit experiment](https://github.com/vive-code-lang/vive/issues/33) · [Hybrid decode gap](https://github.com/vive-code-lang/vive/issues/35)

| Captured mono block | Residual bytes | Tail | Midpoint | Sign |
|---|---:|---:|---:|---:|
| FFmpeg 8.1.1, lossless 16-bit | 200 | 167 | 0 | 256 |
| WavPack 5.9.0, hybrid 24-bit at 4 bits/sample | 136 | 0 | 521 | 256 |

Both clips contain 256 mono samples at 8 kHz. For sample index `i` starting at zero, the lossless PCM is `x = (11*i + i*i % 17) % 63 - 31`. The hybrid PCM is `123457*x + (1234*i) % 7919`. The fixture stores each block’s residual payload and a bitmap of cursors observed immediately before the three calls in the decoder at `36e7c6ac`. The traced and original decoders agreed on every sample, cursor, terminal status and all 68 bytes of channel state after each call. Across both streams the reads cover all eight intra-byte positions. The final group of each stream overlaps its predecessor so every captured read appears.

Each native call replays 16 positions, packing every returned bit behind a leading one. The leading one preserves prefix length when initial bits are zero. A read refusal publishes the completed prefix and the cursor of the failed read. A separate status word makes that refusal observable through Core’s success-only scalar export. Vive, C++ and Rust receive valid, disjoint ABI arguments and do the same packing and cursor updates.

Before timing, the driver checks each of the 76 batches at every byte-length truncation against the original absolute positions. Five additional controls exercise an empty view, the last bit of a one-byte view, and starts at or beyond the end. Timing uses complete batches in a seeded shuffled order. The reported time per bit includes one sixteenth of the native call, gap decoding and output packing. Full residual reconstruction and FFmpeg frame processing have separate costs.
