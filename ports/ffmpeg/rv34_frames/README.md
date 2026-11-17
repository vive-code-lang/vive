# RealVideo frame and slice decoding

[frame.vive](frame.vive) reads the slice directory in each RealVideo packet, selects frames to decode, handles resolution changes, computes temporal reference weights, and presents completed or delayed pictures. [slice.vive](slice.vive) walks the macroblocks, rotates prediction history, filters completed rows, and reports progress to FFmpeg's frame threads. Both RV30 and RV40 use this driver through their codec-specific header and macroblock callbacks.

[lifetime.vive](lifetime.vive) owns the decoder's allocation layout, failure cleanup, and worker-context updates. FFmpeg supplies the frame allocator, reference counts, thread and error-resilience services, and its MPEG video context. The native adapter projects those objects and invokes their APIs.

```sh
P=ports/ffmpeg/rv34_frames
python3 "$P/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$P/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$P/check.py" "$OUT/stock" "$OUT/vive" "$SAMPLES"
make -C "$OUT/vive" SAMPLES="$SAMPLES" fate-rv30 fate-rv40
```

The public API comparison checks send/receive results, picture metadata and all three decoded planes. It exercises both byte orders of the slice directory, damaged offsets and headers, short packets, B pictures without a reference, discard modes, draining, frame threading, and a resolution change with and without allocation failure.
