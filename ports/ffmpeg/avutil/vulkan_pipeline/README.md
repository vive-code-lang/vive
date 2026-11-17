# Vulkan shader pipelines

`pipeline.vive` specializes precompiled SPIR-V, selects push descriptors,
creates descriptor layouts, and links a shader object or compute pipeline.
It also manages push-constant ranges, samplers and destruction. The adapter
constructs typed Vulkan argument records.

The original specialization pointer, entry count and byte count are restored
on every exit, including decompression failure. Temporary shader modules
are destroyed when the binding stage is unsupported.

`check.c` exercises driver callbacks, log output, acquisition failures and
specialization data. Use static Vulkan builds with plain or compressed shaders.

```sh
python3 ports/ffmpeg/avutil/vulkan_check.py ports/ffmpeg/avutil/vulkan_pipeline/check.c \
    --stock "$STOCK" --vive "$VIVE" --work /tmp/vive-vulkan-pipeline
```
