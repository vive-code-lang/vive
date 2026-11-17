# LCEVC video filter

[filter.vive](filter.vive) schedules FFmpeg's `lcevc` filter, negotiates
dimensions and manages the base frame, enhancement data and destination
picture. When the external decoder requests a retry, Surface retains the
input or destination at the stage the decoder reached. Downstream takes
ownership of a delivered frame even when it returns an error. Shutdown
synchronizes the SDK before reclaiming its buffers.

The native adapter maps FFmpeg frame fields, pixel formats and filter links
to the V-Nova decoder API. The external LCEVC decoder performs pixel
enhancement. Builds without the SDK can still install the Surface archive.

```sh
PYTHONPATH=ports/ffmpeg python3 -m avfilter.lcevc.build /tmp/lcevc-filter/link
python3 ports/ffmpeg/avfilter/lcevc/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES/lcevc"
```

Enable `--enable-liblcevc-dec`, the `lcevc` filter, the sample decoders
and demuxers, the rawvideo encoder and the rawvideo/framecrc muxers in both
builds. The Surface build also uses `--enable-libvive-lcevc-filter` and the
archive's include and link paths. Pass `--av1-decoder libaom-av1` to test the
AV1 Matroska sample in builds that expose its BlockAdditional enhancement data.
A single sample path runs just its media comparison.

The checker compares the normal executables' frame timing and geometry,
then relinks their filter objects with a fixed SDK dither seed and compares
all decoded planes. A nonzero test timestamp also fixes the SDK's per-frame
dither. Twelve registered-filter runs cover normal ownership, failed initialization, SDK backpressure,
rejected pictures, property-copy refusal and downstream errors.

For dual-track transport streams, selecting only the base stream tests
passthrough. The checker also reads both members of the FFmpeg stream group,
matches enhancement packets by PTS, and sends the resulting frames through
the registered filter graph. It requires the group's full output dimensions
and verifies that the filter consumes the enhancement side data.
Separate passthrough comparisons cover all six negotiated pixel formats,
including 10-bit, semiplanar and grayscale frames.
