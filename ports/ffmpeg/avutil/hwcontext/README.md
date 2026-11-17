# Hardware devices and frames

The registered Surface implementation of FFmpeg's hardware-context API manages
device ancestry, frame pools, mappings and transfers. The configured backend
table supplies the available drivers. Platform implementations still own their
native device handles, memory and commands.

- `registry.vive` owns the public names and enumerates the compiled devices.
- `device.vive` creates devices, searches their ancestry and releases
  references. It runs backend cleanup before the caller's destructor.
- `frames.vive` manages frame-context lifetime, pool initialization and
  allocation in ordinary or derived contexts.
- `mapping.vive` moves data between software and hardware frames, selects
  transfer and mapping callbacks, retains mapped sources, and manages derived
  frame contexts.

Each module's C adapter supplies FFmpeg struct fields, allocator operations
and typed callback invocations. The checked workers decide when to call them
and what state and errors the public API returns.

To reproduce the callback and reference-count transcripts, point the grader at
stock and Surface FFmpeg builds. The fixture supplies deterministic drivers
while both executables retain FFmpeg's actual hardware-context entry points.

```sh
for area in device frames mapping; do
    python3 ports/ffmpeg/avutil/hwcontext/compare_backends.py \
        "ports/ffmpeg/avutil/hwcontext/${area}_check.c" \
        --stock "$STOCK" --vive "$VIVE" --work "/tmp/vive-hwcontext/$area" || exit
done
```

`native_check.c` uses the installed VideoToolbox or Vulkan driver to allocate
two NV12 frame pools, upload pixels, read them back, and derive and recover a
frame context. Run it with `avutil/compare_client.py` against builds configured
with the same available backend.
