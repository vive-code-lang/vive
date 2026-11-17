# AV1 decoding with Vulkan Video

FFmpeg’s `av1_vulkan` callback uses Surface to choose and deduplicate decoded-picture-buffer slots, map reference names, prepare layer and tile geometry, and submit tile groups. Surface selects inline or persistent session parameters and propagates driver errors. The native adapter fills Khronos structures and calls FFmpeg’s Vulkan helpers.

The combined build uses `--enable-libvive-av1-vulkan`. Its caller is `libavcodec/vulkan_av1.o` when FFmpeg enables `CONFIG_AV1_VULKAN_HWACCEL`. To compare the stock and checked callbacks without a Vulkan device, supply the FFmpeg 8.1.1 source, its configured build, and a Khronos headers directory containing `vulkan/`.

```sh
python3 ports/ffmpeg/av1/vulkan/check.py \
  --source "$FFMPEG_SOURCE" --build "$FFMPEG_BUILD" \
  --headers "$VULKAN_HEADERS/include" --out /tmp/vive-av1-vulkan
```

The comparison matched 56 callback histories and 119,072 bytes of captured picture parameters, reference state and driver calls. A separate case fills the 256-entry tile-size table. Surface reports `AVERROR(ENOSYS)` before appending another tile. The original callback wrote past the table, which Clang’s array-bounds sanitizer reproduced.

To compare pixels on a device, select the same Vulkan device in both binaries and download its frames. Use `p010le` for 10-bit material.

```sh
ffmpeg -init_hw_device vulkan=vk:0 -hwaccel vulkan -hwaccel_device vk \
  -hwaccel_output_format vulkan -c:v av1 -i frames_refs_short_signaling.ivf \
  -vf hwdownload,format=nv12 -threads:v 1 -c:v rawvideo -f rawvideo frames.raw
```

On an NVIDIA GB300 with driver 580.126.16, stock and checked FFmpeg produced identical pixels in six runs totaling 190 frames and 54,700,800 downloaded bytes. The streams covered short-signaled references, nonuniform tiles, a switch frame, operating parameters and 10-bit film grain, with grain both applied and exported. Both binaries rejected the 240×100 decoding-model stream. The driver advertises a minimum AV1 picture height of 128.
