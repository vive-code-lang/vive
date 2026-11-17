# Vulkan buffers and memory

[select.vive](select.vive) picks the first Vulkan memory type supported by the resource that contains the requested flags. [buffer.vive](buffer.vive) uses that choice to create, bind and map buffers, maintain FFmpeg’s buffer pools, and import aligned host memory. It builds dedicated-allocation and device-address chains when requested and keeps the caller’s input AVBufferRef alive for the lifetime of a host import.

The checked worker batches noncoherent memory ranges into one Vulkan call. It uses stack storage for up to 64 eligible ranges and grows the workspace if more are needed. On a flush failure it still unmaps every requested buffer. The C adapter constructs typed Vulkan descriptors, invokes the device dispatch table and accesses FFmpeg's native buffer objects.

Run the two clients against builds with Vulkan enabled and the corresponding Vulkan headers on the compiler's include path. The callback fixture covers partial failures and extension chains. The native client maps real device memory, verifies its contents after unmapping, grows a pool and tests host import when the device enables that extension.

```sh
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/vulkan_buffer/check.c --stock "$BUILD/stock" --vive "$BUILD/vive" --work "$BUILD/vk-buffer-check"
"$BUILD/vk-buffer-check/check-vive" --wide
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/vulkan_buffer/native_check.c --stock "$BUILD/stock" --vive "$BUILD/vive" --work "$BUILD/vk-buffer-native"
```
