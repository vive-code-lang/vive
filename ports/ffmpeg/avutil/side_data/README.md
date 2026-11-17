# Frame side-data arrays

The `frame-side-data` provider implements the nine public symbols defined in FFmpeg 8.1.1’s `libavutil/side_data.c`. The header’s typed `av_frame_side_data_get` calls the checked lookup. AVFrame uses the same provider’s internal append operation when adding a side-data buffer directly to a frame.

[descriptors.vive](descriptors.vive) declares the 32 names and property masks. The build puts them in static FFmpeg descriptors so callers can retain the pointers returned by the public API. [array.vive](array.vive) owns selection, replacement, removal order, sliced views and reference transfer. Native adapters expose the caller’s pointer array and call FFmpeg’s allocator, dictionary and buffer primitives.

The array API distinguishes singleton types from types that allow multiple entries. `UNIQUE` removes matching entries before insertion. `REPLACE` reuses a singleton entry. `NEW_REF` retains the caller’s buffer reference. A successful move clears the input slot. Removing an entry can run an application callback, so the code reads the current array again before swapping its last entry into the vacancy.

Two public calls correct pinned upstream failures. A refused replacement allocation returns NULL and keeps the existing singleton. A `UNIQUE` clone whose source is in the same array detaches that source until its sliced data and dictionary have been cloned. If the clone allocation fails, the entry remains removed as required by `UNIQUE`.

Compare the public transcript and upstream reference against configured stock and Surface builds.

```sh
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/side_data/check.c \
  --stock "$BUILD/stock" --vive "$BUILD/vive" --work /tmp/vive-side-check
make -C "$BUILD/vive" fate-side_data_array
/tmp/vive-side-check/check-vive refused-replacement
/tmp/vive-side-check/check-vive unique-self-clone
```
