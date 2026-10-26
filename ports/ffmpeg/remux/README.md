# Copying selected streams into Matroska

The FFmpeg-linked `vive-ffmpeg` copies the first video stream and, when requested, the first audio stream. The checked driver owns stream selection, header/trailer order, packet selection and cleanup. FFmpeg supplies demux, codec parameters, rational timestamp rescaling and the Matroska writer. Encoded packets pass through without decoding or encoding.

```sh
vive-ffmpeg -copyts -i input.mov -map 0:v:0 -map 0:a:0 -c copy -f matroska output.mkv
cat faststart.mov | vive-ffmpeg -copyts -i - -map 0:v:0 -map '0:a:0?' -c copy -f matroska -
```

An omitted audio map gives video only. An explicit `0:a:0` requires audio; `0:a:0?` skips a missing audio stream. The output follows map order even when audio appeared first in the input. The default waits independently for each selected stream's first key packet. `-copyinkf` includes preceding non-key packets. A new output path is required unless `-y` is supplied. Input and output may be pipes when the container supports the requested seek behavior.

The type of a pending packet keeps its input alive. Mapping it to a destination also retains the writer. Interleaved write consumes its reference on both ordinary outcomes, giving the loop an empty reusable shell. A mapping refusal still owns the filled packet and must discard it. The driver attempts a trailer once after a successful header, including after a packet failure, and closes both contexts. A write failure can publish a packet prefix. FFmpeg controls Matroska's metadata, time base, packet buffering and reconstruction of timestamps on reread. [Checked driver](driver.vive) · [Typed host interface](mux.vive) · [Independent packet and pixel oracle](check.py)

The first release reproduced stock packet payloads and reconstructed timing on tested PNG, MPEG‑4, H.264 and PCM inputs. At the boundary before muxing it still passed two missing DTS values through on the reordered H.264 fixture. Stock FFmpeg estimated −83 and −42 milliseconds there. Both files decoded to the same 48 frames. The oracle records native pre-write timestamps separately from what the Matroska reader exposes.

From `ports/ffmpeg`, build the client using `build.py --ffmpeg-build <built-in-FFmpeg>/vive`. Build a diagnostic client with `--remux-test-hooks`, pass the two binaries to `remux/check.py --stock <built-in-FFmpeg>/stock --app <client> --diagnostic <diagnostic>`, and run `remux/custody_check.py --bin-dir <Core-build>/bin`. The complete case matrix includes independent decoded planes and samples, real negative and absent timestamps, dropped tracks, output aliases, closed pipes and injected refusals.
