# Re-encode delayed MPEG-4 video in one process

The linked Vive command takes a Matroska file containing MPEG-4 Part 2 video and writes a new MPEG-4 stream to Matroska. Vive controls packet selection, both codecs’ send/receive loops, ownership on refusal, frame limits and when to finish the writer. FFmpeg supplies the demuxer, decoder, encoder and video-only muxer. The [two-stream build](#a-video-stream-and-an-audio-stream) writes through the [checked Matroska muxer](../mkv_mux/README.md).

Start with the [linked client setup](../transcode/README.md#build-a-linked-client) and [generate the MPEG-4 clip](../transcode/README.md#decode-a-clip). Re-encoding this input should produce a three-frame `recoded.mkv`.

```sh
"$APP" -threads:v 1 -f matroska -i "$WORK/clip.mkv" \
  -map 0:v:0 -an -c:v mpeg4 -bf 2 -g 12 -q:v 3 -threads:v 1 \
  -f matroska "$WORK/recoded.mkv"
"$STOCK/ffprobe" -v error -count_frames -show_entries stream=nb_read_frames -of csv=p=0 "$WORK/recoded.mkv"
```

Use `-` for stdin or stdout, and `-frames:v N` before the output format to stop after the encoder accepts N pictures. The first video stream must contain fixed-size, progressive, limited-range 8-bit YUV420P pictures at constant frame rate. Its display timestamps must begin at zero and round-trip through the encoder clock. The command retains the sample aspect, color metadata and chroma location admitted for the stream. A stream or frame that calls for display rotation, cropping or a change to the admitted geometry or color profile is refused.

Each command may acquire one input successfully and admit one output while that input is live. A failed input open can be retried. Closing a successful input ends its file authority for that command, even if an encoder still holds frames from it.

## What stays live on retry

The decoder can refuse a compressed packet while the encoder is still holding a decoded picture. The Vive driver keeps the original packet, receives a picture, and submits it to the encoder. If the encoder is full, the driver receives and writes an output packet before trying the same picture again. Only after the encoder accepts the picture can the driver reuse its shell and retry the original decoder packet. The encoder receives the decoder’s original frame and three plane buffers. [Driver](driver.vive) · [Retry and drain operations](stages.vive)

The decoder module owns the compressed input and its close operation. It alone can construct `RecodeAccess`, an empty resource used inside two calls to the encoder module. Those calls can open the configured encoder or receive into an owned frame shell. Both return the permission to the decoder module, which consumes it before returning to its caller. Application code receives only nominal inputs, pictures and frames. Native export of the combined driver requires the two declaring modules’ grants. The separate decode and encode entry points each use their original single grant. [Decoder bindings](../transcode/media.vive) · [Encoder bindings](../encode/codec.vive) · [Rejected clients and grant checks](custody_check.py)

At natural input EOF, the driver drains the decoder and feeds its remaining pictures into the encoder. It then flushes the encoder and writes delayed packets through encoder EOF. At a frame limit, it discards any unaccepted decoder packet and flushes the accepted encoder frames. Every successfully written header gets one trailer attempt, including on failure. At a limit of zero, the pinned stock and checked commands produce an empty Matroska header/trailer that the pinned ffprobe cannot reopen.

The stock reference compares a direct transcode with a separate decode to raw pixels followed by re-encoding. For the 29-picture example, the decoder released its last picture only after its flush. The first encoded packet reached the muxer with DTS −42 ms and reopened with an inferred DTS of −41 ms. The tests compare packet clocks at each stage, independently decoded pixels and the original packet bytes. A ready packet can be received on different sides of the two schedulers’ encoder flush even when all of those observations agree. [Stock corpus and both-host traces](../results/recode/stock/)

## Reproduce

Run the ownership check with the Core tools. Use the stock reference and public client from the linked setup for the media check. The diagnostic client records acquisition, release and the actual backing buffers passed to each codec. Add `--sanitize` to the public and diagnostic builds for client ASan/UBSan.

```sh
python3 ports/ffmpeg/recode/custody_check.py --bin-dir core/.lake/build/bin
python3 ports/ffmpeg/build.py --ffmpeg-build "$FFMPEG_BUILD" \
  --out "$WORK/diagnostic" --recode-test-hooks
python3 ports/ffmpeg/recode/check.py --stock-build "$STOCK" \
  --public "$APP" --diagnostic "$WORK/diagnostic/vive-ffmpeg" \
  --work "$WORK/corpus" --report "$WORK/recode.json"
```

The default linked build runs the two codecs sequentially. Stock can decode the next picture while encoding the previous one. On the M5 its two workers jointly used 1.69–1.70 CPU seconds per elapsed second in the four sampled large runs. [Acceptance on two hosts](../results/recode/checked/) · [Native ownership](../results/recode/native/) · [Authoring cost](../results/recode/authoring/) · [Whole-command timing](../results/recode/bench-runs/a096baa/) · [CPU and stage measurements](../results/recode/diagnostics/)

## Two-worker build

Build with `--parallel-recode` to run the same Matroska command with the checked decoder on a worker and the checked encoder on the calling thread. Use the same `-threads:v 1` options and media profile shown above.

```sh
python3 ports/ffmpeg/build.py --ffmpeg-build "$FFMPEG_BUILD" \
  --parallel-recode --out "$WORK/parallel"
```

The decoder parks with its input open while the encoder borrows the selected stream to write the header. A capacity-one queue then passes each original `AVFrame` to the encoder. Each successful exchange gives the sender an empty descriptor to reuse. A refused offer leaves the picture with the decoder. Closing the receiver wakes both a sender waiting on a full queue and a decoder waiting for pipe input. Output failure still returns an error after both workers finish. The queue's spare frame is allocated before opening the destination, so a failure to acquire it preserves any existing output file.

The Vive procedures own both codec loops, the frame limit, retries, drain and trailer. Native code starts and joins the one decoder thread, authenticates the endpoints, synchronizes the queue and implements cancellable I/O. Both checked worker exports require grants for the decoder bindings, encoder bindings and worker module. [Checked workers](parallel.vive) · [Native handoff](parallel.c) · [Move and refusal checks](parallel_custody_check.py) · [Generic mailbox and native frame witness](experiments/transfer/)

### Horizontal flip

Add `-vf hflip` after `-i INPUT` in the two-worker command to flip the progressive 8-bit YUV420P video. A decoder may still share a reference picture’s planes after it transfers the frame shell. The encoder worker obtains fresh output planes and calls the existing checked row reversal for Y, U and V. It replaces the contents of the original shell only after the complete picture succeeds. An encoder retry reuses those same filtered planes. A command without the filter still sends the original planes. [Checked row reversal](../hflip.vive) · [Frame adapter](host.c)

The filtered checker compares the public FFmpeg command with a second encoder fed independently reversed Y/U/V rows. It checks the complete packet payload, display and pre-mux clocks, and decoded output for natural and capped streams. The native frame test holds actual decoder references across a forced picture allocation refusal, continues decoding on the same decoder, and checks an odd-sized frame with negative stride. [Filtered media replay](hflip_check.py) · [Retained decoder frames](hflip_frame_check.c)

At 320×192 and 640×360 the complete filtered command took 1.038× and 1.041× stock time on the M5, and 0.949× and 0.990× on the two-core Xeon. The timings include process startup and all codec and container work. [Both-host measurements, ownership probes and source costs](../results/recode/hflip/)

### A video stream and an audio stream

With `--parallel-recode`, `-map 0:v:0 -map 0:a:0 -c:v mpeg4 -bf 2 -g 12 -q:v 3 -threads:v 1 -c:a copy` re-encodes the video and copies the first mono 48 kHz PCM16 track to the same Matroska output. Each stream runs to its own EOF. The supplied cases cover audio ending first, video ending first, and a delayed audio track. [Complete command and accepted profile](av/README.md) · [Two-stream results](../results/recode/av/)
