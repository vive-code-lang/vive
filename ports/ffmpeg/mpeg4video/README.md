# MPEG-4 Part 2 video

The `mp4v` provider implements the video parser, resynchronization prefix, prediction-buffer reset and direct B-frame motion used by FFmpeg’s MPEG-4 Part 2 decoder and encoder. The parser retains its rolling start code across packet boundaries and distinguishes VOP, slice and extension start codes. Direct motion derives frame or field vectors from the collocated reference macroblock and its display time.

`common.vive` contains the bitstream boundaries and motion arithmetic. `motion.vive` selects reference fields and publishes the forward and backward vectors. `parser.vive` drives header parsing, frame assembly, metadata and timestamp updates. The native adapter projects FFmpeg’s picture structures and accesses the shared frame assembly and picture-header services.

## Verification

From the repository root, point the checker at paired FFmpeg 8.1.1 builds with the registered MPEG-4 decoder, encoder, parser, and rawvideo output.

```sh
python3 ports/ffmpeg/mpeg4video/check.py --build "$OUT" \
  --samples "$FATE_SAMPLES/mpeg4" --out "$OUT/results"
```

The C probe compares motion vectors and flag state, then splits a real video stream into one-byte, three-byte and larger fragments and compares each parsed frame and header. The process-level checks decode Studio DPCM, packed B-frames, Xvid VLC, resolution changes, and truncated or damaged input. Six encoder configurations exercise B-frames, quarter-sample motion, data partitions, interlaced coding and custom quantization. The checker compares encoded packets and decoded frame checksums against the stock build.
