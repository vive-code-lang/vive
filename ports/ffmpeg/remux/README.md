# Copying selected streams into Matroska

For the corresponding container boundaries, see [MOV input](../mov/README.md) and [Matroska output](../mkv_mux/README.md). Stream copy does not exercise a codec decoder or encoder.

The FFmpeg-linked `vive-ffmpeg` copies the first video stream and, when requested, the first audio stream. The checked driver owns stream selection, header/trailer order, packet selection and cleanup. FFmpeg supplies demux, codec parameters, rational timestamp rescaling and the Matroska writer. Encoded packets pass through without decoding or encoding.

```sh
vive-ffmpeg -copyts -i input.mov -map 0:v:0 -map 0:a:0 -c copy -f matroska output.mkv
cat faststart.mov | vive-ffmpeg -copyts -i - -map 0:v:0 -map '0:a:0?' -c copy -f matroska -
```

An omitted audio map gives video only. An explicit `0:a:0` requires audio; `0:a:0?` skips a missing audio stream. The output follows map order even when audio appeared first in the input. The default waits independently for each selected stream's first key packet. `-copyinkf` includes preceding non-key packets. A new output path is required unless `-y` is supplied. Input and output may be pipes when the container supports the requested seek behavior.

The type of a pending packet keeps its input alive. Mapping it to a destination also retains the writer. Interleaved write consumes its reference on both ordinary outcomes, giving the loop an empty reusable shell. A mapping refusal still owns the filled packet and must discard it. The driver attempts a trailer once after a successful header, including after a packet failure, and closes both contexts. A write failure can publish a packet prefix. FFmpeg controls Matroska's metadata, time base, packet buffering and reconstruction of timestamps on reread. [Checked driver](driver.vive) · [Typed host interface](mux.vive) · [Independent packet and pixel oracle](check.py)

The driver advances a decode clock for each selected input, including when it drops a leading non-key packet. It fills a missing decode timestamp (DTS) from the current clock without inventing a presentation timestamp (PTS). The host supplies native packet metadata and rational rescaling. A separate checked step keeps outgoing timestamps monotonic for each mapped stream. It permits equal DTS when the muxer allows them.

These operations affect real files even when the container hides the difference. On the reordered H.264 fixture the first two estimated DTS values are −83 and −42 milliseconds. All 48 tuples at the writer matched stock. A backward PCM sequence of 0, 64, 32 and 192 ms reached the writer as 0, 64, 64 and 192 ms, preserving sample bytes. An elementary H.264 packet with no presentation timestamp still failed in the muxer. The oracle records these pre-write values separately from what a reader reconstructs. Seek/trim options, timestamp discontinuity repair and arbitrary stream maps are outside this command profile. [Matched clock and failure results](../results/remux/clock/) · [Original baseline](../results/remux/baseline/)

From `ports/ffmpeg`, build the client using `build.py --ffmpeg-build <built-in-FFmpeg>/vive`. Build a diagnostic client with `--remux-test-hooks`, pass the two binaries to `remux/check.py --stock <built-in-FFmpeg>/stock --app <client> --diagnostic <diagnostic>`, and run `remux/custody_check.py --bin-dir <Core-build>/bin`. The complete case matrix includes independent decoded planes and samples, real negative and absent timestamps, dropped tracks, output aliases, closed pipes and injected refusals.
