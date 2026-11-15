# FFmpeg allrgb and allyuv

Use the registered `allrgb` source to generate every RGB color in one fixed 4096×4096 RGB24 frame. The checked source sets its format and time base, draws one cached image, clones it for each request, stops at the configured duration, and releases the image on graph teardown. The `allyuv` source uses the checked pixel row and its original FFmpeg scheduler. Its original native row handles overlapping planes.

The upstream media builder enrolls both registered sources in `--profile checked`. The builtin profile also includes them. From this repository, a configured run can compare stock and checked programs with the genuine upstream FATE target.

```sh
python3 ports/ffmpeg/upstream/media_build.py --mode both --profile checked --archive /path/to/n8.1.1.tar.gz --out /tmp/ffmpeg-testsrc --cc clang
```

`registered.c` exercises the original AVFilterGraph with independently allocated signed pitches, a retained frame and a full backing-store pixel comparison. `allrgb_faults.c` runs real allocator, clone and output-queue failures in the original registered graph. It includes the `TestSourceContext` declaration from the exact original `vsrc_testsrc.c` and links against the configured FFmpeg archives. The `allrgb-ownership.md` table identifies each division of responsibility, including the signed timestamp endpoint.
