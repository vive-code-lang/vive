# Registered MOV sample sizes

With `--enable-libvive-mov`, FFmpeg 8.1.1's MOV demuxer calls one checked Vive procedure to unpack the complete `stsz` or `stz2` array. It handles 4-, 8-, 16- and 32-bit samples, writes FFmpeg's native-endian array, and preserves its signed-64 aggregate byte limit.

FFmpeg still owns AVIO, allocation, fixed-size entries and packet indexing. The [standalone reader](../README.md) uses the same [packed-size routine](../size_field.vive).

The configured checked `libavformat/mov.o` imports `vive_mov_unpack_sizes`. Stock imports no Vive symbol. The stock and checked executables returned identical FFprobe packet/stream reports and payload dumps across 13 files and both transports, with 784 packet observations and 27 byte-identical FFmpeg stream copies. The fixtures include real AVC/AAC and timed-text packets in all four field widths. A checked-source mutation halved each timed-text packet's registered size. Direct tests cover 32 arrays in both output byte orders and 96 short-buffer or sum-overflow refusals. The endian test uses an alternate byte layout on x86. [Linux results](linux-results.json)

To run the same scope, supply the FFmpeg 8.1.1 codeload archive, a built Core and a stock FFmpeg fixture generator with MOV, AAC and subtitle encoding. The optional external libx264 seed encoder creates the compressed video once. All stock packet and command comparisons use the pinned source.

```sh
for mode in stock vive mutant; do
    python3 ports/ffmpeg/mov/registered/build.py --archive "$ARCHIVE" --out "$WORK/build" \
        --mode "$mode" --native-c "$CORE/.lake/build/bin/nativeC" --runtime "$CORE/runtime"
done
python3 ports/ffmpeg/mov/registered/check.py --build "$WORK/build" --fixture-stock "$FIXTURE_STOCK" \
    --seed-encoder "$ENCODE" --work "$WORK/check" --report "$WORK/results.json"
```

For an existing combined build, apply [the upstream patch](ffmpeg.patch), stage `libvive_mov.a` and `mov_sample_sizes.h` using `build.library`, and configure `--enable-version3 --enable-libvive-mov`. The registered MOV reader's other sample tables and demux callbacks remain upstream. The patch retains its upstream LGPL-2.1-or-later context.
