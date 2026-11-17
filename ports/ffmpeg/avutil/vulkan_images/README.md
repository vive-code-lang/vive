# Vulkan image views

`formats.vive` describes pixel families, shader format names, channel order and
the permitted Vulkan view formats. `format.vive` selects the representation,
image aspect and component permutation. `views.vive` creates per-plane views,
keeps them alive through command execution and builds image barriers from the
last queued frame state.

A set of views belongs to the command queue once its dependency is accepted.
If the queue refuses it, Surface releases the created views and leaves the
caller's output untouched. FFmpeg 8.1.1 read that view array after freeing it.

Use static Vulkan-enabled FFmpeg builds for the software driver and real
device checks.

```sh
python3 ports/ffmpeg/avutil/vulkan_check.py \
    ports/ffmpeg/avutil/vulkan_images/{check,native_check}.c \
    --stock "$STOCK" --vive "$VIVE" --work /tmp/vive-vulkan-images
```
