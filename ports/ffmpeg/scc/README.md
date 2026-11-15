# Scenarist closed captions

The `scc` demuxer recognizes the Scenarist signature, reads timecodes and caption words, and queues captions with their original timestamps, durations and file offsets. The muxer writes the format header and caption lines. Its in-progress word count and line state remain visible to FFmpeg's AVIO callbacks. FFmpeg owns text decoding, packet allocation, subtitle queue storage and CEA-608 decoding.

The ordinary FFmpeg package registrar discovers both `libavformat/sccdec` and `libavformat/sccenc`. The two callers import five and two Vive roots respectively when configured with `--enable-libvive-scc`. The default FFmpeg build retains the native implementation.

From this checkout, run the comparison against matched FFmpeg n8.1.1 stock and Vive build directories with the original FATE `sub/witch.scc` present.

```sh
python3 ports/ffmpeg/scc/check.py \
  --stock "$STOCK" --vive "$VIVE" --samples "$SAMPLES" --out "$OUT"
```

The comparison runs the upstream `fate-sub-scc` and `fate-sub-scc-remux` targets. It checks file and stdin transport, retained packets and decoded subtitles after close, stream and packet allocation failures, and muxer state from AVIO callbacks.

An empty caption stream also exercises the FFmpeg frontend. Its decoder thread may close the codec before the encoder opens. The frontend owns a copy of the decoded header through that transition. The same 94-byte SCC input over a file and stdin must produce the complete 576-byte ASS header saved in the tests.

Set `$SAMPLES` to the FATE sample root containing `sub/witch.scc`. Both build directories must expose the FFmpeg libraries used by the public API clients; a standalone executable alone is insufficient.
