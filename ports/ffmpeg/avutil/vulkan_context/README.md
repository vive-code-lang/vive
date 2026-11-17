# Shared Vulkan contexts

`properties.vive` selects queue families, translates image usage and format
flags, queries driver capabilities, and owns the frame and device references
in an FFmpeg Vulkan context. Each query rebuilds the extension chain in
declaration order. Callers can refresh a populated context. An allocation
failure releases the queue arrays already acquired by that query.

`catalog.vive` describes return values, compatible flags and the extension
required by each property structure. The C adapter reads struct layouts from
the installed Vulkan headers and calls the typed driver table.

Run the callback fixtures and live device check against static FFmpeg builds
with Vulkan enabled.

```sh
python3 ports/ffmpeg/avutil/vulkan_check.py \
    ports/ffmpeg/avutil/vulkan_context/{check,native_check}.c \
    --stock "$STOCK" --vive "$VIVE" --work /tmp/vive-vulkan-context
```

FFmpeg 8.1.1 can loop when refreshing a populated extension chain, and can
dereference a missing allocation during layout, video queue and cooperative
matrix queries. The checked client also accepts `--twice` and `--refuse`
to exercise refresh and allocation refusal.
