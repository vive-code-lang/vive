# H.264 decoder configuration

`ff_h264_decode_extradata` accepts Annex B parameter sets and the AVC configuration record found in MP4. [extra.vive](extra.vive) reads both forms, selects the SPS and PPS decoders and updates the stream's NAL length width. A malformed SPS can be retried with the complete NAL and with truncation allowed. The avcC path re-escapes damaged parameter-set records when the caller permits recovery. It preserves FFmpeg’s size and allocation errors as well as its acceptance of some damaged camera recordings.

The adapter holds the FFmpeg packet and scratch storage for the duration of the call. The shared NAL splitter and parameter-set decoders operate on the original references. FFmpeg supplies input padding, which can provide a final count or length byte on a truncated avcC record. The combined build enables `--enable-libvive-h264-extra`. [Registered entry point](ffmpeg.patch)

To compare both implementations, set `FFMPEG_STOCK_BUILD` to a configured and built stock FFmpeg 8.1.1 directory with H.264 enabled. From the repository root run

```sh
mkdir -p /tmp/vive-extra
H26X="$PWD/ports/ffmpeg/h26x"
PYTHONPATH=ports/ffmpeg python3 -m h26x.extradata.build /tmp/vive-extra/link --core "$PWD/core" --no-local-exports
make -C "$FFMPEG_STOCK_BUILD" -f Makefile -f "$H26X/service_check.mk" \
  CHECK_SOURCE="$H26X/extradata/check.c" CHECK_LIB=/tmp/vive-extra/link/libvive_h264_extra.a \
  CHECK_OUT=/tmp/vive-extra/extra-check /tmp/vive-extra/extra-check
/tmp/vive-extra/extra-check
```

The worker is compared with the original libavcodec function for decoded parameter-set contents, returned errors, the selected stream mode and the NAL length width before and after errors.
