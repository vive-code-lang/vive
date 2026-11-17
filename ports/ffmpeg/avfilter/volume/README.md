# Audio volume

FFmpeg's registered `volume` filter uses [Surface sample maps](../../volume.vive) for U8, S16, S32, float and double audio. The same scalar processes packed and planar frames. A writable frame is edited in place. A shared frame writes directly into a new plane. Only logical samples belong to the view passed to Surface.

FFmpeg's S32 kernels disagree at exact half-sample boundaries. The portable kernel rounds halves upward, SSE2 and AVX follow the caller's floating-point rounding mode, and the Atom kernel rounds halves away from zero and clips to a symmetric range. The adapter reads the selected arithmetic policy. Surface expresses the frame arithmetic with the standard library's ambient floating-point operations where the caller controls the result.

[control.vive](control.vive) selects accepted formats, evaluates volume changes, handles ReplayGain metadata and updates expression variables. FFmpeg supplies the expression parser and evaluator, logging, frame side data and the platform math functions. In fixed precision a finite Q8 value that fits in `int32_t` converts in Surface. An out-of-range conversion uses the same native cast as the original FFmpeg build.

[frame.vive](frame.vive) owns forwarding, allocation, silence, plane traversal and disposal. Unity forwards the original frame, including shared inputs. A nonpositive fixed gain allocates a silent frame. The native adapter uses FFmpeg's frame, buffer and channel-layout APIs. The Surface workers replace FFmpeg's auxiliary floating-point DSP allocation.

Build and compare both registrations with the repository's pinned FFmpeg archive.

```sh
python3 ports/ffmpeg/upstream/volume_build.py --mode both --archive "$FFMPEG_ARCHIVE" --out "$BUILD" --fate
python3 ports/ffmpeg/avfilter/volume/check.py "$BUILD"
python3 ports/ffmpeg/volume_check.py --builds "$BUILD" --out "$BUILD/results" --fate-builds "$BUILD"
```

The graph comparison checks raw samples, frame metadata and ownership, ReplayGain, command updates, invalid expressions and unnegotiable formats. The separate signed-16 suite exhausts the input domain at 17 gains and exercises plane failure paths. The stock and candidate builds each run FFmpeg's upstream `fate-filter-volume`.
