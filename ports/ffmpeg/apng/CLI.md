# APNG commands

The standalone `vive-ffmpeg` encodes and decodes animated PNG (APNG) with the checked parser, raster codec and compositor. It uses system zlib for compression. A named input is recognized by its `acTL` chunk, even if the file ends in `.png` or `.bin`. Use `-f apng` to select the format explicitly. A `.apng` destination selects the APNG muxer. `-`, `pipe:0` and `pipe:1` select standard I/O. [Direct image API](README.md) · [Command](command.c)

## Round-trip two frames

From the repository root with the [Core toolchain](../../../core/README.md), a C compiler and zlib development headers, build the standalone client and encode two 1 × 1 frames at 2 fps. Each frame occupies four bytes in red, green, blue, alpha order.

```sh
(cd core && lake build nativeC)
WORK=$(mktemp -d)
python3 ports/ffmpeg/build.py --out "$WORK/client"
APP="$WORK/client/vive-ffmpeg"
python3 -c 'import sys; sys.stdout.buffer.write(bytes.fromhex("ff0000ff 00ff00ff"))' > "$WORK/frames.rgba"
"$APP" -f rawvideo -pixel_format rgba -video_size 1x1 -framerate 2 -i "$WORK/frames.rgba" -c:v apng -plays 1 -f apng "$WORK/two.apng"
"$APP" -f apng -i "$WORK/two.apng" -fps_mode passthrough -pix_fmt rgba -f rawvideo "$WORK/decoded.rgba"
cmp "$WORK/frames.rgba" "$WORK/decoded.rgba"
```

A successful `cmp` returns 0 with no output. The decoded file contains an opaque red pixel followed by an opaque green pixel. To copy the compressed packets, run `"$APP" -i "$WORK/two.apng" -c:v copy -f apng "$WORK/copy.apng"`.

## Timing and I/O

- Use `-fps_mode passthrough` for one raw output frame per decoded frame. Rawvideo defaults to CFR. The APNG muxer defaults to VFR. `-r` sets an explicit input or output rate, and `-framerate` sets the raw input rate. The APNG command probes at most 21 frames when no output rate is specified. It compares standard frame rates at both half-tick phases. [Checked probe](probe_rate.vive) · [Pinned FFmpeg probe](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/demux.c)
- `-ignore_loop 1` emits one play by default. `-ignore_loop 0` honors the declared repeat count. `-frames:v` bounds output frames, including a raw export from an infinite-loop source. `-default_fps` and `-max_fps` control APNG input delays. `-nofind_stream_info` disables cadence probing. The test uses it for finite repeat checks because the stock CLI’s preliminary pass can otherwise consume loop state before decoding.
- `-plays` accepts `0..65535`. `-final_delay` takes a duration in seconds, including rational or decimal input. Without a final override, the last re-encoded frame repeats the previous duration. `-enc_time_base demux -fps_mode passthrough` retains source packet times to the demux clock’s precision. Both APNG fields must fit 16 bits, so some durations require the nearest representable fraction. FFmpeg stores demuxed packet duration in a signed 32-bit field. A wrapped or zero duration makes no timestamp advance in this CLI; the direct API retains the wide nonnegative PNG duration. [Pinned demuxer](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/apngdec.c) · [Pinned muxer](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/apngenc.c)
- One re-encoded frame produces ordinary PNG. A zero-frame encode produces the PNG signature and `IEND`, with the stock empty-encoder failure status. Multi-frame output to a pipe stores the known count. Stock’s nonseekable writer uses `UINT32_MAX`. The CLI recognizes that stream encoding, checks its control CRC, counts actual frames, and validates the completed animation with the strict direct parser. Files with this encoding also work.
- `-c:v copy` reads checked packet bounds and timing without inflating the frame data. It retains the compressed image data and preserves stock’s key-packet handling, one-frame conversion, original `acTL`, and rewriting of zero/zero delays. Under `-frames:v`, a multi-frame packet copy can retain a source `acTL` count larger than the copied frame count, just as stock does. The strict file API continues to refuse mismatched counts. [Packet-copy control](cli.vive)
- Input is spooled/mapped before decoding. Invalid decoded frame data, strict short raw tails (`-xerror`), invalid options, existing destinations without `-y`, and input/output aliases fail before replacing a destination. A raw tail after complete frames is skipped by default. A closed output pipe fails. Stream write failures can leave a prefix.

## Scope

The encoder takes full-canvas RGBA8 frames. Raw input can explicitly select `rgba`, `rgb24`, `rgb48be`, `gray`, `gray16be`, `ya8`, `ya16be`, `monob` or `monow` through the existing RGBA conversion path. APNG output uses color type 6 at 8 bits per sample. Source-native high-depth output, `pal8`/YUV raw input, arbitrary output pixel formats, metadata preservation on re-encode, stock encoder delta optimization, protocol URLs and the full FFmpeg filter graph remain separate work. The compared time modes cover this APNG image command. They do not qualify the common scheduler for other containers or codecs. Nonzero-x packed subrectangles retain the documented standalone behavior. [Module scope](README.md)

## Reproduce

Prepare the matched FATE binaries as described in the [module guide](README.md#reproduce). Run the CLI comparison against an actual production build, then repeat with `--sanitize` on the app build. The producer asks the separate pinned `ffprobe` for packet positions in time and durations. It also compares compressed stream copies, source and output frame caps, pipe counts, and sentinel-preserving errors. [CLI producer](cli_check.py) · [Retained result](cli-results-macos.json)

```sh
case_dir=$PWD/.research-cache/ffmpeg/apng-fate
app_dir=$PWD/.research-cache/ffmpeg/apng-cli
python3 ports/ffmpeg/build.py --native-c "$PWD/core/.lake/build/bin/nativeC" --out "$app_dir"
python3 ports/ffmpeg/apng/cli_check.py --cli "$app_dir/vive-ffmpeg" \
  --fate-builds "$case_dir" --results "$app_dir/apng-cli-checks.json"
```
