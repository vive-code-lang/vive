# Buffered MPEG-4 encoding

The FFmpeg-linked `vive-ffmpeg` reads one progressive 8-bit YUV420P YUV4MPEG2 stream, encodes MPEG-4 Part 2 with up to two B pictures between reference pictures, and muxes the result into Matroska. The frame rate comes from the Y4M header. This profile fixes the GOP size at 12 and the quantizer at 3.

## Encode a clip

Start with the [linked client setup](../transcode/README.md#build-a-linked-client). From the repository root, generate progressive Y4M input and pipe it through the encoder. The final command should print `12`, including the buffered frames released at EOF.

```sh
"$STOCK/ffmpeg" -v error -f lavfi -i testsrc2=size=64x48:rate=24 -frames:v 12 -f yuv4mpegpipe "$WORK/input.y4m"
"$APP" -f yuv4mpegpipe -i - -an -c:v mpeg4 -bf 2 -g 12 -q:v 3 -f matroska "$WORK/encoded.mkv" < "$WORK/input.y4m"
"$STOCK/ffprobe" -v error -count_frames -show_entries stream=nb_read_frames -of csv=p=0 "$WORK/encoded.mkv"
```

## Frame ownership and errors

Vive schedules input reads, encoder submission, packet writes, flush and trailer. A refused send creates a `RetryFrame` that owns the original frame and encoder. Receiving a packet releases the two back to the scheduler, which can write the packet and resubmit that frame. An accepted null frame switches the encoder to `DrainingMpeg4`, whose only packet operation is receive. A mux write consumes its packet even when writing fails. After a successful header the checked program attempts one trailer and closes the output. [Checked loop](driver.vive) · [Private resource definitions and foreign operations](codec.vive) · [Rejected ownership examples](custody_check.py)

The linked library supplies the Y4M demuxer, MPEG-4 compression and Matroska writer. The hybrid Y4M registration calls existing Vive routines for the formats it supports. Files and pipes use FFmpeg I/O; a limit counts input frames and the encoder can emit several buffered packets during flush. MPEG-4 is lossy, and Matroska may infer or omit an initial DTS. The independent checker compares packet payloads, pre-mux timestamps, stored and inferred packet times, and decoded frames in presentation order. [Command oracle](check.py) · [Build the paired libraries](../upstream/media.md)

MPEG-4 emits limited-range YUV. For explicitly full-range Y4M input, two checked byte maps convert luma and chroma in the writable packet. Untagged and limited-range samples pass directly to the encoder. The retained libswscale implementation supplies the independent control. [Checked maps](range.vive) · [Range oracle](range_check.py) Historical map timings used a compiler-generated C loop that bypassed the checked body; Core `fc13a806` retired that path. Those timings do not measure the current checked implementation. [Native boundary](../../../core/runtime/README.md)

A bad next frame marker ends input with a diagnostic. Passing `-xerror` makes that demux error fail the command. In either case, the scheduler first flushes frames the encoder already accepted. A short final plane is an ordinary demux EOF in FFmpeg 8.1.1. The input must be progressive native 4:2:0. [Host operations](host.c) · [Accepted flags](command.c)

`-frames:v N` stops before reading frame N+1. With `-xerror`, stock FFmpeg’s input worker can report a malformed marker beyond that limit; the same nine-frame source gave different stock exit statuses from a file and from stdin. Vive leaves the unread tail alone. The accepted packets match in both cases.

## Check the encoder

The first check validates ownership without FFmpeg. The command check compares the public output and observes the diagnostic client's packet clocks and error paths.

```sh
python3 ports/ffmpeg/encode/custody_check.py
python3 ports/ffmpeg/build.py --ffmpeg-build "$FFMPEG_BUILD" --out "$WORK/encode-hooks" --encode-test-hooks
python3 ports/ffmpeg/encode/check.py --stock-build "$STOCK" --public "$APP" --diagnostic "$WORK/encode-hooks/vive-ffmpeg" --report "$WORK/encode.json"
```

The recorded command runs retain the submitted and stored clocks, decoded pictures, resource transitions, file cases and native controls. The matched C arm differs from the Vive arm only in its scheduler. [Correctness and replay](../results/encode/scheduler/) · [Source-authoring comparison](../authoring/encode/) · [Complete process timings](../results/encode/bench.md)
