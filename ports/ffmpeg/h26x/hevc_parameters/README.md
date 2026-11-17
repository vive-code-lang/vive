# HEVC short-term reference pictures

FFmpeg calls `hevc_short_term_rps` when an HEVC sequence parameter set or a
slice defines its short-term reference pictures. Surface decodes explicit and
predicted sets, orders signed displacements, carries the used-picture mask and
reports damaged syntax. The worker borrows the padded input, reads its
Exp-Golomb codes, and returns the exact bit position on every exit. It
borrows a predecessor in a sequence parameter set or the reference bank
in a slice. The adapter binds those views to FFmpeg’s existing storage.

Build against the pinned FFmpeg archive from the repository root.

```sh
python3 ports/ffmpeg/h26x/hevc_parameters/build.py stock --out /tmp/hevc-rps --archive "$FFMPEG_ARCHIVE"
python3 ports/ffmpeg/h26x/hevc_parameters/build.py vive --out /tmp/hevc-rps --archive "$FFMPEG_ARCHIVE"
python3 ports/ffmpeg/h26x/hevc_parameters/check.py /tmp/hevc-rps/stock /tmp/hevc-rps/vive
make -C /tmp/hevc-rps/vive SAMPLES="$FATE_SAMPLES" fate-hevc-conformance-RPS_A_docomo_4
```

The differential client records every displacement and flag, unused slots,
the status and the bit offset on return. Additional HEVC files passed to the
checker run through both complete FFmpeg decoders and compare decoded frames.
