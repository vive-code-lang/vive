# Channel names and layouts

The `channels` provider implements the public functions in FFmpeg 8.1.1's `libavutil/channel_layout.c`. Surface reads channel identifiers and layout strings, describes layouts, resolves channel indices and subsets, checks equivalence, and plans lossless or lossy retyping. The standard iterator and the default channel counts share the 40 ordered layouts in [catalog.vive](catalog.vive).

[parse.vive](parse.vive) builds native, custom, unspecified and ambisonic layouts, including named extra channels. FFmpeg's shared option tokenizer supplies quoted and escaped list items. [layout.vive](layout.vive) and [query.vive](query.vive) interpret custom records through bounded byte views. Retyping finishes the read before [lifetime.vive](lifetime.vive) replaces the map. A failed allocation can therefore preserve the original layout and its opaque pointer where the public API requires it.

The native adapter publishes C structures and stable pointers, performs FFmpeg allocation, and appends checked output to the caller's `AVBPrint`. The host's `strtol` supplies its platform-specific `errno` behavior for an empty numeric conversion.

Run the official reference and the public API differential against the combined build.

```sh
make -C "$BUILD/vive" fate-channel_layout
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/channel_layout/check.c --stock "$BUILD/stock" --vive "$BUILD/vive" --work "$BUILD/channel-layout-check"
```
