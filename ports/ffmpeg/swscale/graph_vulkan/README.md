# Vulkan frame operations

With `--enable-libvive-swscale-graph-vulkan`, Surface lowers FFmpeg's
supported read, write, clear and channel-permutation operations to compute
shaders. FFmpeg supplies the Vulkan device, GLSL compiler and SPIR-V linker.
Surface orders image synchronization, plane bindings, dispatch, completion
and device replacement. A device-local transfer handles identity copies and
copies of surviving planes when an alpha channel is dropped.

A compiled shader stays at one address for its lifetime. It owns its
execution pool and keeps its device alive until the pool and shader are
released. The adapter binds raw storage views in the logical plane order
selected by the graph. It returns an error to `sws_scale_frame` if the supplied
image cannot expose that view. A later frame can use the same context.

Run the independent Vulkan clients with

```sh
python3 ports/ffmpeg/swscale/graph_vulkan/check.py \
    --stock /path/to/stock/build --vive /path/to/registered/build
```

Configure both builds with Vulkan and unstable swscale. Enable the same
SPIR-V compiler in both to test shader execution. Builds without a SPIR-V
compiler can still run the device-copy cases.

FFmpeg 8.1.1's Vulkan backend shallow-copies a shader after registration.
Its command pool retains the original address, and freeing a short shader
can try to free its old stack-local source buffer. The stock client therefore
observes public admission and captures the original GLSL and SPIR-V before
teardown. It runs FFmpeg's software scaler on the uploaded pixels to obtain
independent expected output. For identical formats it uses libavutil's
plane copy, which includes the last chroma row at odd heights. The registered
client executes the GPU work, downloads the result and destroys its resources
normally. Direct dispatches cover packed and planar `u8`, `u16`, `u32` and
`f32` pixels. The test also changes devices on a reused context, retries after
an incompatible image view and runs a shader with smaller workgroup limits.

The pinned Vulkan operation implementation is by Lynne and is licensed under
[LGPL-2.1-or-later](../../upstream/licenses/COPYING.LGPLv2.1).
