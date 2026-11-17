# Vulkan shader descriptor bindings

`bindings.vive` registers a shader with an execution pool, writes image and buffer descriptors, and records shader, descriptor-set and push-constant commands. Each execution context owns a row of descriptor sets. A singular set sends the same write to every row. A push descriptor records its write directly into the current command buffer.

Registration scales the shader’s descriptor counts separately for each pool. The pool takes ownership of a registration only after both allocations and the Vulkan descriptor-set call succeed. Its fixed shader table returns `ENOSPC` when full.

Build FFmpeg with Vulkan enabled. The Surface configuration also enables `--enable-libvive-vkbind`. Run the typed callback client and the compute client against the two static builds:

```sh
src=ports/ffmpeg/avutil/vulkan_bind
work=/tmp/vive-vulkan-bind
mkdir -p "$work"
spirv-as --target-env vulkan1.0 "$src/write_word.spvasm" -o "$work/write_word.spv"
VIVE_VKBIND_SHADER="$work/write_word.spv" python3 ports/ffmpeg/avutil/vulkan_check.py \
    "$src/check.c" "$src/native_check.c" --stock "$STOCK" --vive "$VIVE" --work "$work"
```

The compute client submits work through three contexts and reads the stored words back. It exercises per-context sets, broadcast writes and push descriptors when the driver supports them. Run the built candidate `check/vive/client` with `--retry`, `--reuse` or `--capacity` for failed registration, shader reuse between different-sized pools, and the fixed registry boundary.
