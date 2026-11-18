# Waveform implementation checkpoint

The four Surface modules contain projection for FFmpeg 8.1.1's eight waveform
modes, subsampled lowpass tinting, instantaneous and historical envelopes,
graticule rasterization, format selection, slice dispatch, and frame control.
All 12 public roots exported with the Core native compiler. Three isolated M5
checks exercised mirrored lowpass accumulation, row-parade geometry, and
retention of per-column extrema across frames.

The registered filter still runs upstream `libavfilter/vf_waveform.c`. Its native
binding, build package, registered frame comparisons, physical Xeon run, and
four upstream waveform FATE tests remain open. The remaining work starts by
binding the foreign operations declared in `flow.vive` to FFmpeg's frame
allocation, plane views, graticule tables, and slice executor.

From the repository root, this exports the four projection routines into a
temporary directory.

```sh
mkdir -p /tmp/vive-waveform
core/.lake/build/bin/nativeC export-many \
  ports/ffmpeg/avfilter/video_waveform/project.vive /tmp/vive-waveform \
  waveform_lowpass vive_waveform_lowpass waveform_tint vive_waveform_tint \
  waveform_components vive_waveform_components waveform_fill vive_waveform_fill
```
