# Raw aptX and aptX HD

Use FFmpeg's registered `aptx` or `aptx_hd` input format to read raw elementary streams through the checked demux callbacks. Their checked callbacks create a two-channel stream using the `sample_rate` option (48,000 Hz by default). Each full packet contains 256 compressed blocks, or 1,024 bytes for aptX and 1,536 bytes for aptX HD. A short final packet stays valid when its size is a multiple of the codec’s four- or six-byte block. An incomplete block keeps FFmpeg’s corrupt flag.

The shared `PacketRead` value owns the original read result until the format consumes it, including on errors. FFmpeg still allocates the AVStream and AVPacket, performs AVIO reads, indexes regular inputs and owns packet buffers. Its encoders, decoders and raw output formats are independent. The ordinary package loader installs the two callbacks with `--enable-libvive-aptx-demux`.

## Reproduce

Use a built Vive Core compiler, Clang, NASM, the pinned FFmpeg 8.1.1 Git source archive (commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`) and an FFmpeg FATE sample directory. The two original inputs are `audio-reference/luckynight_2ch_44kHz_s16.wav` and `audio-reference/chorusnoise_2ch_44kHz_s16.wav`. Run from the repository root.

```sh
export VIVE_STDLIB="$PWD/core/std"
python3 ports/ffmpeg/upstream/media_build.py --mode both --profile checked \
    --archive "$ARCHIVE" --out "$OUT" --native-c "$NATIVEC" --cc clang
python3 ports/ffmpeg/aptx/check.py --stock "$OUT/stock" --vive "$OUT/vive" \
    --samples "$SAMPLES" --work "$OUT/aptx-observed"
python3 ports/ffmpeg/aptx/source_control.py --build "$OUT" --native "$NATIVEC" \
    --observed "$OUT/aptx-observed" --work "$OUT/aptx-control" --cc clang
```

The checker runs the original `fate-aptx` and `fate-aptx-hd` targets. It compares stream fields, all compressed packet bytes, decoded audio, short files, actual pipes, allocation failures and I/O errors. A public AVFormat client holds the first packet through demuxer close. The source control first asks the compiler to accept an abandoned packet, then replaces only the checked packet reader in an original FFprobe link and compares the final packet flags.
