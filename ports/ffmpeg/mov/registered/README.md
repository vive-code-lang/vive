# Registered MOV demuxer

FFmpeg 8.1.1's MOV reader calls eleven Surface procedures when configured with
`--enable-libvive-mov`. They operate on the native sample table, current clock
or borrowed packet in place.

| Code | Decision in Surface |
| --- | --- |
| [Packed sizes](sizes.vive) | Decode all four `stz2` widths and variable `stsz` entries into FFmpeg's allocated table. Refuse aggregate sizes above signed 64-bit range. |
| [Decode time](run_clock.vive) and [composition time](ctts_run.vive) | Clip defective decode durations and repay the clock drift in later runs. Interpret signed presentation offsets, including terminal runs. |
| [Random access](sync_sample.vive) and [packet flags](packet_flags.vive) | Combine full and partial sync samples with random-access groups. Set disposable packet flags from sample dependencies. |
| [Audio grouping](audio_group.vive), [MP3 admission](mp3_packet.vive) and [producer version](handbrake.vive) | Choose fixed-frame audio groups, recognize MPEG-audio headers and read legacy HandBrake versions used by the MP3 parser policy. |
| [Lossless audio](lossless.vive) and [cover art](cover.vive) | Read ALAC configuration and FLAC STREAMINFO headers. Resolve QuickTime artwork from its declared type and the encoded image. |

FFmpeg supplies its AVIO handle, allocations, diagnostics and the surrounding
MOV parser. [Offset and sync table readers](../index/) and [audio sample
descriptions](../sound/) register their own Surface procedures.

## Qualify a configured pair

Use the [paired build directories and scratch path](../../libraries.md#choose-the-build)
(`STOCK`, `CHECKED` and `WORK`) from the repository root. Set `FIXTURE_FFMPEG` to a movie encoder with MPEG-4 support, such as `"$STOCK/ffmpeg"`.

The [timeline check](timeline_check.py) generates a small MPEG-4 movie with
reordered frames, then varies its decode times, signed composition times, sync
samples and dependency flags. It compares file and pipe reads, interval seeks,
decoded frames and the full `AVPacket.flags` value through libavformat.

```sh
python3 ports/ffmpeg/mov/registered/timeline_check.py \
    --stock "$STOCK" --checked "$CHECKED" --encoder "$FIXTURE_FFMPEG" \
    --work "$WORK/times" --report "$WORK/times.json"
```

## Packed sample sizes

The retained size-table study compared FFprobe packet/stream reports and payload dumps across 13 files and both transports, with 784 packet observations and 27 byte-identical FFmpeg stream copies. The fixtures include real AVC/AAC and timed-text packets in all four field widths. A checked-source mutation halved each timed-text packet's registered size. Direct tests cover 32 arrays in both output byte orders and 96 short-buffer or sum-overflow refusals. The endian test uses an alternate byte layout on x86. [Linux results](linux-results.json)

To run the same scope, supply the FFmpeg 8.1.1 codeload archive, a built Core and a stock FFmpeg fixture generator with MOV, AAC and subtitle encoding. Set `ENCODE` to an FFmpeg executable with libx264 to create the compressed video once. Use `ARCHIVE` from [source setup](../../upstream/README.md#prepare-the-source-and-compiler) and `STOCK` from a builtin build as the fixture generator. All stock packet and command comparisons use the pinned source.

```sh
CORE="$PWD/core"
for mode in stock vive mutant; do
    python3 ports/ffmpeg/mov/registered/build.py --archive "$ARCHIVE" --out "$WORK/build" \
        --mode "$mode" --native-c "$CORE/.lake/build/bin/nativeC" --runtime "$CORE/runtime"
done
python3 ports/ffmpeg/mov/registered/check.py --build "$WORK/build" --fixture-stock "$STOCK" \
    --seed-encoder "$ENCODE" --work "$WORK/check" --report "$WORK/results.json"
```

