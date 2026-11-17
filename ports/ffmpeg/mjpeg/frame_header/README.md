# JPEG start-of-frame markers

The registered MJPEG callback asks Surface to interpret the SOF body, including JPEG-LS, lossless DNG/Bayer, AVI field pairs and SMV JPEG. The reader commits each group of native fields when FFmpeg makes it observable. A rejected component, a failed format negotiation and a failed progressive allocation therefore leave different prefixes of decoder state in place. [Frame reader](frame.vive)

The format policy classifies component sampling, precision, Adobe and RGB labels, range and palette state. It also calculates how each component must be upscaled. The build converts the named Surface format keys to FFmpeg's public pixel-format enum on the target, including its native-endian aliases. [Format selection](formats.vive) · [Binding](sof_adapter.h)

The configure switch is `--enable-libvive-mjpeg-sof`. With a combined build in `$build`, run the direct comparison from the repository root.

```sh
python3 ports/ffmpeg/mjpeg/frame_header/check.py --stock "$build/stock" \
  --link "$build/link" --work /tmp/vive-jpeg-sof
```

The comparison uses real FFmpeg codec contexts, application format selection and AVFrame allocation. It inspects the cursor, state, logs, progressive allocations and publication on each return, including deliberately refused allocations and a controlled hardware start callback. The hardware test exercises callback delivery and status handling on the CPU. Actual device decoding requires a separate run.

`media.py` accepts two program directories, a `--sequence` of complete JPEG pictures, `--files` for marker mutation and a `--report` path. Use different sizes, precisions and sampling patterns in the sequence to exercise reconfiguration of one decoder. For malformed JPEG-LS comparisons use controls with the same existing JPEG-LS sample-interleave policy.
