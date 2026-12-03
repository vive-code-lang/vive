# FFplay Vulkan renderer

`device.vive` creates a libplacebo renderer from an FFmpeg Vulkan device or creates the Vulkan device through libplacebo and imports it into FFmpeg. It chooses and fills queue families, merges required and optional extensions, and releases everything acquired by either path. The FFplay configure probe uses the same version predicate for the native translation unit and the checked call inventory. SDL 2.0.6 and libplacebo API 278 enable rendering. Without them, the checked factory returns no renderer and FFplay selects SDL.

`frames.vive` selects an existing Vulkan frame, hardware map, hardware transfer, CPU map, or CPU transfer according to the input and the driver result. It controls the destination pool, crop and background parameters, rendering, and presentation. It caches a pool only after initialization succeeds, so a failed request can be retried. The transfer-format list is released with its pool, and the device shell is released on teardown. The C files adapt native structs and invoke SDL, FFmpeg, Vulkan and libplacebo.

Use matching FFmpeg builds configured with Vulkan, libplacebo and SDL. The checked build also needs `--enable-libvive-ffplay-renderer`.

Use the variables from the [paired player setup](../README.md#build-and-compare).

```sh
python3 ports/ffmpeg/play/upstream/renderer/check.py \
  --stock "$STOCK/ffplay" --vive "$VIVE/ffplay" --sdl-prefix "$SDL_PREFIX" \
  --faults --out "$WORK/renderer"
```

Supply `--vulkan-prefix` and `--icd` for an isolated loader or driver. The public-API check opens a hidden native window, creates both kinds of device, uploads a patterned NV12 picture, and presents CPU and Vulkan frames with each background. It compares actual pixel bytes as well as driver results. On drivers that cannot read or copy the swapchain, it renders the same image again to a readable texture with the same format and parameters. The receipt records the readback method.

Add `--input PATH` with a short video to compare the full players' decoded frames and the ordered sequence of presented pictures. Repaints of the same pixels at the same timestamp are counted separately. `--faults` exercises device refusals, cache replacement, a failed initialization followed by a retry, and transfers across device types. `--frames-only` runs those frame decisions on a machine with the build headers and no display.
