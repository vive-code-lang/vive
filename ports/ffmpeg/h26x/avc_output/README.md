# AVC frame output

With `--enable-libvive-avc-output`, FFmpeg sends H.264 pictures through Surface for presentation metadata and display-order selection. [Pinned H.264 decoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h264_slice.c#L1170)

[presentation.vive](presentation.vive) uses the picture-timing SEI, field picture-order counts and coded structure to set interlacing, repetition and top-field-first. It schedules common SEI side data and consumes timecodes after FFmpeg has handled their attachment. [reorder.vive](reorder.vive) maintains the recent picture-order window, selects from delayed pictures up to the next key frame or reset, and applies the recovery and corrupt-output policies.

To compare against the pinned private functions with real FFmpeg structures, build stock and candidate as sibling directories. Run the probe from the repository root.

```sh
provider=ports/ffmpeg/h26x/avc_output
out=/tmp/vive-avc-output
for mode in stock vive; do
  python3 "$provider/build.py" "$mode" --out "$out" --archive "$archive" --core core --native "$PWD/core/.lake/build/bin/nativeC"
done
make -C "$out/stock" -f Makefile -f "$PWD/ports/ffmpeg/h26x/service_check.mk" avc-output-check \
  CHECK_OUT=avc-output-check CHECK_SOURCE="$PWD/$provider/output_check.c" CHECK_LIB="$out/link/libvive_avc_output.a"
"$out/stock/avc-output-check"
```

The comparison checks the complete queue and reference identities, POC window, recovery and frame flags. Frame-property cases include malformed SEI, unavailable side data and S12M binary and text timecodes.
