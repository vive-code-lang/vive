# LADSPA host

The registered `ladspa` filter loads LADSPA generators and effects through
their native descriptor callbacks. Surface selects the plug-in, assigns audio
and control ports, applies control defaults and ranges, owns each instance
and schedules frame processing. A mono effect can run independently on each
channel of a multichannel input.

[frames.vive](frames.vive) handles frame reuse, latency compensation and
sample timestamps. At EOF it feeds silence to the **input** ports. This lets
a mono-to-stereo effect emit its final delayed samples. FFmpeg 8.1.1 can abort
on that case because it allocates padding with the output channel layout.

Configure FFmpeg with `--enable-ladspa --enable-libvive-ladspa` to select the
checked host. The LADSPA SDK supplies `ladspa.h`. The plug-in shared library
supplies the DSP code. Both are optional for the rest of FFmpeg.

```sh
export PYTHONPATH=ports/ffmpeg
export CPATH="$LADSPA_INCLUDE"
for mode in stock vive; do
  python3 -m avfilter.audio_plugins.ladspa.build "$mode" --archive "$FFMPEG_ARCHIVE" --out "$BUILD"
done
python3 -m avfilter.audio_plugins.ladspa.check "$BUILD/stock/ffmpeg" "$BUILD/vive/ffmpeg" --sdk-include "$LADSPA_INCLUDE"
```

The comparison builds a real plug-in in a temporary directory and exercises
in-place and separate buffers, channel remapping, generators, control updates,
instance failures, and latency across frame boundaries.
