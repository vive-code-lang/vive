# HDR Vivid T.35 decoding

The HEVC SEI decoder passes Chinese HDR Vivid user data to
`ff_parse_itu_t_t35_to_dynamic_hdr_vivid`. With `--enable-libvive-hdr-vivid`,
[vivid.vive](vivid.vive) reads the T.35 payload and writes the caller’s
`AVDynamicHDRVivid` record. Start codes 1 through 7 carry a single window
with MaxRGB statistics, up to two tone maps, spline curves and saturation
gains. Other start codes update the code byte and finish successfully.

FFmpeg can expose fields written before a truncated payload is rejected.
Two length checks use spline and saturation counts already present in the
destination. The [adapter](hdr_vivid_adapter.h) describes the record using
FFmpeg’s native field offsets and array strides. Surface preserves prior
fields and writes each decoded numerator and denominator in place. It uses
the common checked bitreader with FFmpeg’s readable padding, declared end
and cursor limit.

To compare the registered build with stock, run from the repository root.

```sh
python3 ports/ffmpeg/h26x/hdr_vivid/build.py stock --out /tmp/vivid --archive ffmpeg.tar.gz
python3 ports/ffmpeg/h26x/hdr_vivid/build.py vive --out /tmp/vivid --archive ffmpeg.tar.gz
python3 ports/ffmpeg/h26x/hdr_vivid/check.py /tmp/vivid/stock /tmp/vivid/vive \
  --sample "$FATE_SAMPLES/hevc/hdr_vivid_h265_sample.hevc"
make -C /tmp/vivid/vive SAMPLES="$FATE_SAMPLES" fate-hevc-hdr-vivid-metadata
```

The differential compares the complete destination after each return,
including previous spline counts, nonzero bytes after the declared end,
unsupported start codes and invalid input sizes. The stream comparison
checks frame checksums and the HDR Vivid side data reported by ffprobe.
The libavutil allocator and frame-side-data constructor retain their native
allocation and AVFrame interfaces.
