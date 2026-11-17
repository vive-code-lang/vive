# Image utilities

FFmpeg’s public image APIs use the pixel descriptor to lay out, allocate, copy, and fill planes. `layout.vive` reads the descriptor to compute component steps, line sizes, plane sizes, plane offsets and buffer sizes. `allocation.vive` manages the allocation steps and palette initialization. The adapter allocates FFmpeg-owned memory and exposes the caller’s pointer arrays to those workers.

`planes.vive` handles subsampled images, palettes and packed output. `transfer.vive` copies rows with positive or negative strides. A plane with overlapping input and output ranges uses a single writable view of the shared bytes. Packing preserves the caller’s padding and emits palette words in little-endian order. On x86 the uncached-copy entry points use FFmpeg’s CPU flags to select the same observable padding width as the upstream implementation.

`color.vive` builds a repeating row pattern from descriptor fields, including bitstream, packed and big-endian formats. It shares component geometry and stores with `../pixdesc/component.vive`. When a row overwrites a caller-owned stride, the packing and painting workers read its new value before advancing to the next row.

Run the public clients against two configured FFmpeg builds. `check.c` covers registered formats, allocation, plane copies, packing, fills and aliases. `layout_check.c` exercises descriptor limits, palette contents, error outputs and overlapping output arrays. FFmpeg’s `make fate-imgutils` runs the maintained upstream reference.

```sh
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/imgutils/check.c --stock "$BUILD/stock" --vive "$BUILD/vive" --work /tmp/vive-imgutils-check
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/imgutils/layout_check.c --stock "$BUILD/stock" --vive "$BUILD/vive" --work /tmp/vive-imgutils-layout
```
