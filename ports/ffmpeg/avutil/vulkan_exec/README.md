# Vulkan command execution

[pool.vive](pool.vive) builds execution contexts, distributes them across queues, sizes result-query buffers and releases host and Vulkan allocations. A command pool can exist before its command buffer or execution context. Initialization tracks each resource separately so a failed driver allocation can release what it acquired.

[work.vive](work.vive) records dependencies and owns them until submission completes or recording fails. A binary wait takes ownership of its semaphore. A binary signal leaves ownership with its caller. AVFrame wrappers for the same Vulkan image share one dependency. Timeline values and deferred frame barriers become visible after the queue accepts submission.

A reset fence has no outstanding work until submission succeeds. The private execution state distinguishes it from a pending submission, so a failed recording can be waited, retried or released without waiting on an unsignalled fence.

The native client fills and reads a Vulkan buffer, submits two binary semaphores across execution contexts, and observes an NV12 frame timeline and image barrier.

```sh
python3 ports/ffmpeg/avutil/vulkan_check.py ports/ffmpeg/avutil/vulkan_exec/check.c ports/ffmpeg/avutil/vulkan_exec/native_check.c --stock "$BUILD/stock" --vive "$BUILD/vive" --work "$BUILD/vk-exec-check"
"$BUILD/vk-exec-check/check/vive/client" --rollback
"$BUILD/vk-exec-check/check/vive/client" --abandoned
```
