# Copying selected streams into Matroska

The FFmpeg-linked `vive-ffmpeg` copies the first video stream and, when requested, the first audio stream. The checked driver owns stream selection, header/trailer order, packet selection and cleanup. FFmpeg supplies demux, codec parameters, rational timestamp rescaling and the Matroska writer. Encoded packets pass through without decoding or encoding.

## Copy packets

Build the [linked client](../transcode/README.md#build-a-linked-client), then create a small video-only MOV. The optional audio map lets the command accept the same input with or without an audio track. The resulting Matroska file should contain a single `mpeg4` stream. [MOV input](../mov/README.md) · [Matroska output](../mkv_mux/README.md)

```sh
"$STOCK/ffmpeg" -v error -f lavfi -i testsrc2=size=64x48:rate=24 -frames:v 3 -c:v mpeg4 -movflags +faststart "$WORK/input.mov"
"$APP" -copyts -i - -map 0:v:0 -map '0:a:0?' -c copy -f matroska "$WORK/copied.mkv" < "$WORK/input.mov"
"$STOCK/ffprobe" -v error -show_entries stream=codec_name -of csv=p=0 "$WORK/copied.mkv"
```

An omitted audio map gives video only. An explicit `0:a:0` requires audio; `0:a:0?` skips a missing audio stream. The output follows map order even when audio appeared first in the input. The default waits independently for each selected stream's first key packet. `-copyinkf` includes preceding non-key packets. A new output path is required unless `-y` is supplied. Input and output may be pipes when the container supports the requested seek behavior.

## Packet ownership and clocks

The type of a pending packet keeps its input alive. Mapping it to a destination also retains the writer. Interleaved write consumes its reference on both ordinary outcomes, giving the loop an empty reusable shell. A mapping refusal still owns the filled packet and must discard it. The driver attempts a trailer once after a successful header, including after a packet failure, and closes both contexts. A write failure can publish a packet prefix. FFmpeg controls Matroska's metadata, time base, packet buffering and reconstruction of timestamps on reread. [Checked driver](driver.vive) · [Typed host interface](mux.vive) · [Independent packet and pixel oracle](check.py)

The driver advances a decode clock for each selected input, including when it drops a leading non-key packet. It fills a missing decode timestamp (DTS) from the current clock without inventing a presentation timestamp (PTS). The host supplies native packet metadata and rational rescaling. A separate checked step keeps outgoing timestamps monotonic for each mapped stream. It permits equal DTS when the muxer allows them.

These operations affect real files even when the container hides the difference. On the reordered H.264 fixture the first two estimated DTS values are −83 and −42 milliseconds. All 48 tuples at the writer matched stock. A backward PCM sequence of 0, 64, 32 and 192 ms reached the writer as 0, 64, 64 and 192 ms, preserving sample bytes. An elementary H.264 packet with no presentation timestamp still failed in the muxer. The oracle records these pre-write values separately from what a reader reconstructs. Seek/trim options, timestamp discontinuity repair and arbitrary stream maps are outside this command profile. [Matched clock and failure results](../results/remux/clock/) · [Original baseline](../results/remux/baseline/)

## Compare against stock

Run the ownership check with the Core tools, then build a diagnostic client to observe timestamps at the writer and inject failures.

```sh
python3 ports/ffmpeg/remux/custody_check.py
python3 ports/ffmpeg/build.py --ffmpeg-build "$FFMPEG_BUILD" --out "$WORK/remux-hooks" --remux-test-hooks
python3 ports/ffmpeg/remux/check.py --stock "$STOCK" --app "$APP" --diagnostic "$WORK/remux-hooks/vive-ffmpeg" --report "$WORK/remux.json"
```

The command check compares independently decoded planes and samples and includes negative and absent timestamps, dropped tracks, output aliases, closed pipes and injected refusals.
