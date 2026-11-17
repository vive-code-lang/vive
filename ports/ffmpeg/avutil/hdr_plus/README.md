# HDR10+ T.35 metadata

The Surface codec implements libavutil’s public `av_dynamic_hdr_plus_from_t35` and `av_dynamic_hdr_plus_to_t35`. Field declarations supply the bit width and rational scale for both directions. The decoder keeps FFmpeg’s group checks and partially written metadata on malformed packets. The writer accepts size-only calls, caller storage and library-allocated output. AVFrame side data and allocation use libavutil's native APIs. [Surface implementation](codec.vive)

The FFmpeg 8.1.1 reader accepts the saturation flag independently of tone mapping. Its writer reserves space for every saturation flag and emits it only for a tone-mapped window. The Surface writer preserves caller-owned bytes beyond the emitted payload and zeros that space when the library allocates the buffer. Tests distinguish the two ownership modes. [Public API comparison](probe.c)

```sh
python3 ports/ffmpeg/avutil/hdr_plus/build.py stock --archive "$ARCHIVE" --out "$BUILD"
python3 ports/ffmpeg/avutil/hdr_plus/build.py vive --archive "$ARCHIVE" --out "$BUILD"
python3 ports/ffmpeg/avutil/hdr_plus/check.py "$BUILD/stock" "$BUILD/vive"
make -C "$BUILD/vive" SAMPLES="$FATE" fate-hevc-hdr10-plus-metadata
```

On Apple arm64, 3,226 parser comparisons matched the original return values and all fields, including retained values on refusal. For the 668 accepted inputs, the runner compared output under caller-buffer, allocator, insufficient-space and allocation-failure modes, then changed the input rationals and repeated the comparison. The original HDR10+ HEVC metadata FATE test also passed. [Corpus and runner](check.py)
