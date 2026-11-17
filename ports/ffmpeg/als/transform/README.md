# MPEG-4 ALS channel and float transforms

The `als-transform` provider replaces channel correlation in `alsdec.c`, float sample reconstruction and the masked Lempel–Ziv (MLZ) dictionary. The surrounding decoder retains the FFmpeg packet, channel arrays and output frame. Its Surface [Rice reader](../blocks/bits.vive) is shared with integer prediction.

[Correlation](correlation.vive) decodes channel dependencies and reconstructs their central and time-shifted taps. It uses each existing visited word to track the depth-first traversal and restores that word after processing its channel. [Floating-point decoding](float.vive) reads each length-prefixed appendix, normalizes the integer prediction, applies the frame’s common scale factor with binary32 rounding, and restores the omitted mantissa bits. [MLZ](mlz.vive) carries its dictionary across both parts, channels and frames.

The RM23 reference encoder and an older distributed stream use opposite bit orders for the two channel flags and for MLZ codewords. The decoder reads the first compressed field under both interpretations. A fresh dictionary can begin with a literal or a control code. It keeps the established order across dictionary resets and uses the RM23 order while the input is ambiguous. A float predictor uses 24 integer bits even though the output stores 32 IEEE bits.

Run the native oracle with a configured FFmpeg 8.1.1 tree. It compares channel graph state, dictionary entries, errors, consumed bits and sample words. The corrected native control changes the two wire reads, appendix framing and float arithmetic independently of the Surface implementation. Unmodified FFmpeg remains the control for the unaffected branches.

```sh
python3 ports/ffmpeg/als/transform/check.py --stock /path/to/ffmpeg-build --out /tmp/als-oracle
```

Run the independent media test with a built RM23 reference executable, stock and checked `ffmpeg` executables, and the FATE sample directory. It encodes 37 complete inputs and compares every decoded sample with the source both with and without strict CRC checking. Building the optional reference tool from [RM23 commit 0bc7739](https://github.com/MartinEesmaa/mp4als/tree/0bc77399df3e8bcadf2ebbf0d503ef76db73dc84) does not add a dependency to the decoder.

```sh
python3 ports/ffmpeg/als/transform/reference_check.py --reference /path/to/mp4als \
    --stock /path/to/stock/ffmpeg --checked /path/to/vive/ffmpeg \
    --samples /path/to/fate-samples --out /tmp/als-reference
```

On M5, unmodified FFmpeg reproduced the seven generated integer inputs. The checked decoder also reproduced all 30 floating inputs. Each of the seven official ALS FATE targets passed on both decoders. The sample distribution includes one further float stream, `als_07_2ch192k32bF.mp4`. The checked decoder returned all 23,002,704 bytes and matched its stored PCM CRC32 of `d5b3d840`. RM23 emitted the full byte count with a CRC failure. Stock FFmpeg omitted the last frame under strict checking.

The port derives from FFmpeg 8.1.1, copyright 2009 Thilo Borgmann and 2016 Umair Khan, under LGPL-2.1-or-later.
