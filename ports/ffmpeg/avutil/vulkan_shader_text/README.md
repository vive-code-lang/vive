# Vulkan shader source

`source.vive` selects the binding stage, builds the GLSL header, declares
descriptor bindings, counts their pool requirements and formats debug output.
`text.vive` holds GLSL literals and the properties of each descriptor type.
The adapter appends to AVBPrint and exposes typed FFmpeg fields.

`check.c` covers precompiled inputs, mesh and ray stages, optional extensions,
all eleven descriptor types, repeated sets, storage formats and immutable
samplers. Its `--short` mode exercises empty and one-byte storage layouts.

```sh
python3 ports/ffmpeg/avutil/vulkan_check.py ports/ffmpeg/avutil/vulkan_shader_text/check.c \
    --stock "$STOCK" --vive "$VIVE" --work /tmp/vive-vulkan-shader-text
```
