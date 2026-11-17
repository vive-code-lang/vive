# PCM codec selection

FFmpeg uses `ff_get_pcm_codec_id` to choose a codec from the sample width, floating-point flag, byte order and one signedness bit per storage width. Surface rounds integer depths to bytes and selects the corresponding storage class. Floating-point requires exactly 32 or 64 bits. The C boundary maps each supported class to the pinned library's `AVCodecID` enum. [Storage classes](kind.vive) · [Native enum table](vive_pcm_id_adapter.h)

Enable `--enable-libvive-pcm-id` in the combined build. To compare the actual libavformat mapper against the configured default FFmpeg 8.1.1 build, run:

```sh
python3 ports/ffmpeg/pcm/format_id/check.py /path/to/stock
```

The 312,000 comparisons cover all 256 low-byte signedness masks, the neighboring depth boundaries, negative mask and depth values, both byte orders, and noncanonical true flags. They check the native enum value for each call.

Mogball authored the retained shared mapper at `14fdd116a`. The FFmpeg-derived code retains its upstream LGPL terms.
