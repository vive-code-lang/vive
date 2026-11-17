# DRM PRIME hardware frames

[drm.vive](drm.vive) implements FFmpeg's registered DRM device, frame-pool, mapping and transfer callbacks. It maps each descriptor object once, lays out software planes in layer order, and retains the mappings until the last mapped frame is released. Successful mappings issue DMA synchronization at the start and end of access. If a later mapping or frame attachment fails, the worker rolls back the mappings already made.

[drm_adapter.h](drm_adapter.h) supplies the Linux and libdrm calls, FFmpeg frame operations, and typed access to the public descriptors. A user-supplied frame pool supplies the DRM descriptors and owns their file descriptors.

Build both FFmpeg variants on Linux with libdrm enabled. The public test uses real shared mappings of two memfds, including a multi-layer image with a negative stride. It covers reads, writes, transfers, cleanup after a partially mapped descriptor, the kernel's unsupported DMA sync response, and the lifetime of a mapped frame clone.

```sh
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/hwcontext_drm/check.c --stock "$BUILD/stock" --vive "$BUILD/vive" --work "$BUILD/drm-check"
```
