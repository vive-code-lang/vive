# Codec configuration queries

The Surface query resolves an explicit codec or the one attached to an AVCodecContext. A codec callback receives the caller’s context, flags and output pointers. The default query selects the table for each media type, counts entries up to the field’s native sentinel, and returns permanent compact lists for color ranges and alpha modes. A context with no codec returns EINVAL and leaves both outputs alone.

Register with `--enable-libvive-codec-capabilities`. Use the public `check.c` client with `avutil/compare_client.py`. It queries every configured codec and exercises all eight configuration fields, missing lists, permissive colorspace, the optional count and an independent custom codec callback.
