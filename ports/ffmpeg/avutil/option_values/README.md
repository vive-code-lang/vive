# Typed media options

FFmpeg's image-size, pixel-format, sample-format and channel-layout getters and
setters use the checked workers in `typed.vive`. The read path distinguishes a
missing option from a type error. The write path uses the resolved target and
preserves the public lookup and read-only errors. The image getter publishes
width before reading height, including when an output points into the field.
Channel layouts use libavutil's copy operation and its allocation semantics.

`range.vive` clips a declared format range to the format enumeration. The
typed API uses that range literally. The text API also supports FFmpeg's
convention that a declared zero-to-zero range means every format.

`public.c` calls the public getters and setters directly. It exercises child
lookups, partial and overlapping size outputs, format boundaries, custom
channel maps, self-copy and allocator refusals. Video-rate get and set continue
to call the common numeric AVOption procedures.
