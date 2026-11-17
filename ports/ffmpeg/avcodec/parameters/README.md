# Codec parameters

The `codecpar` provider implements the five AVCodecParameters entry points in FFmpeg 8.1.1. `fields.vive` defines the defaults and one bidirectional mapping between the parameter and context fields. `parameters.vive` selects the fields for the media type, copies channel layouts, allocates padded extradata and duplicates side data in order. As each side-data entry is acquired it becomes part of the destination, so an allocation failure leaves it safe to free.

The C adapter projects the native structures, exposes the allocator and calls FFmpeg's channel-layout and side-array services. Runtime code uses the same FFmpeg library interfaces as other consumers.

Use `ports/ffmpeg/avutil/compare_client.py` with `check.c` and the stock and registered builds. The public trace covers all media types, both context directions, parameter copies, duplicate side-data types, empty entries, self-copy and allocation failures at different transfer stages.
