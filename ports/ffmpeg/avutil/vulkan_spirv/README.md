# Vulkan GLSL compiler drivers

FFmpeg builds its GLSL compiler driver into both libavfilter and libswscale. The
`--enable-libvive-vulkan-spirv` option selects the checked driver in both copies.
FFmpeg's `--enable-libshaderc` or `--enable-libglslang` selects the SDK.
The SDK still parses GLSL and produces the SPIR-V binary.

`shaderc.vive` manages options, result diagnostics and binary ownership.
`glslang.vive` manages process initialization across concurrent compiler
instances and releases intermediate shaders and programs on each failure path.
The drivers share Vulkan stage selection and debug policy in `policy.vive`.
The SDK adapter headers construct native C structs and call the SDK.
The typed Surface catalog provides glslang's resource limits and each SDK's
stage constants.

Given stock and selected FFmpeg builds with the same SDK, compare diagnostics,
complete SPIR-V binaries and error outputs using

```sh
python3 ports/ffmpeg/avutil/vulkan_check.py ports/ffmpeg/avutil/vulkan_spirv/check.c \
    --stock /path/to/stock --vive /path/to/selected --work /tmp/vive-spv
```

On Linux, exercise SDK initialization, compiler allocation failure, result
destruction and three synchronized waves of six concurrent compiler instances
with `check_lifetime.py` and the same three options. Stock shaderc leaves its
failed compilation result allocated. The selected driver releases it after
logging and preserves the caller's data pointer and size on failure.
