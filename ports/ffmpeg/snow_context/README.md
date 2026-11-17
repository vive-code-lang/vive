# Snow pictures, subbands and reference frames

Snow shares picture state between its encoder and decoder. The Surface initialization path sizes the forward and inverse wavelet workspaces, allocates the reference-frame shells, and initializes the motion-vector scaling table once. The block grid rounds up to full 16×16 macroblocks and accounts for the frame's subdivision depth. [Picture and reference management](context.vive)

A frame header supplies the plane count, chroma subsampling and decomposition depth. Surface lays out each subband from the finest level down, including the row stride, buffer offsets and parent. It replaces each coefficient array in decoder order. A refused allocation leaves the partially updated layout available to cleanup or a retry. The same module initializes the band, header and block entropy models. [Subband layout](bands.vive)

When a frame starts, the oldest reference shell becomes the new current picture. Keyframes start a new reference set. An inter frame counts usable pictures back to the preceding keyframe and reports an empty reference set. FFmpeg supplies typed frame fields, allocation, reference counting, thread-once synchronization and callback tables. [Native bindings](snow_context_adapter.h)

```sh
port=ports/ffmpeg/snow_context
python3 "$port/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$port/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$port/check.py" "$OUT/stock" "$OUT/link"
```

The differential compares 16 initialization and allocation-failure states, 1,200 subband layouts and retries, and 256 key and inter frame rotations. It also checks the model bytes, scaling matrix and resized block grids. The public FFmpeg build combines this provider with the [Snow predictor](../snow_motion/README.md) and [quarter-pixel interpolation](../h264_mc_luma/README.md). [Direct comparison](check.c) · [Registration](ffmpeg.patch)
