# FFmpeg Surface qualification at handoff

Use the [source checkpoint](README.md) to recover the team's work. The largest combined product that completed the original FFmpeg test suite on Apple M5 Max used Vive `5d987402c849` plus the integration edits recorded in `481-package/sources.json`. It built upstream FFmpeg 8.1.1 from commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The newer source snapshot contains further ports with their own test results.

| Build or comparison | Result |
|---|---|
| M5 Max, 481 selected Surface packages and 510 archives | The original `ffmpeg`, `ffprobe` and `ffplay` linked and started. Both the command build and `make fate` exited 0. All 5,341 configured FATE reports returned 0. |
| M5 Max, 643 selected packages and 672 archives | Archive installation and configure succeeded after the edits listed in `643-package/sources.json`. The program build stopped in `libavcodec/pngdec.o` and `libswscale/rgb2rgb.o`. The PNG fragments could not resolve their generated result headers. The swscale YUV unpack adapter could not compile with its selected row helpers. This build has no end-to-end run. |
| Xeon Platinum 8573C, full configured FATE | Stock passed all 5,343 cases. The last integrated Surface run, at `863d1dd73dcda7df1e7c50cabc5e5e44451a6b89`, produced 5,327 passes, 15 failures and one dependent test without a verdict. The product build exited 0 and FATE exited 2. Later snapshots stopped during the product build. |
| Format selection and buffered probing, M5 Max and Xeon Platinum 8573C | Each host matched 1,401 stock API observations. On M5, 15 real files produced identical ffprobe output. Three stream-copy remuxes produced 94,114 identical container bytes. |
| Filter format negotiation, M5 Max and Xeon Platinum 8573C | Each host matched 2,865 merge and validation records byte-for-byte, including wildcard layout queries that can rebind list owners. The M5 build with the three negotiation providers and two libavformat providers also passed all 5,341 configured FATE tests. |
| TrueHD core filter with the Surface MLP implementation, M5 Max | Stock and selected clients matched 128 Atmos access units, 205 output packets, 219 receive statuses and seven cold-process checksum transitions. |

## Linux FATE

On the Intel Xeon Platinum 8573C, upstream FFmpeg passed all 5,343 selected cases. Checked revision `863d1dd73dcda7df1e7c50cabc5e5e44451a6b89` compiled successfully. Its FATE run exited 2 with 5,327 passes, 15 failed reference comparisons and one dependent case without a verdict. The original output differences were in FLAC. These are observations of this Linux revision. The final source checkpoint has no complete Linux FATE run.

Restore the two original summaries, make logs and per-target table with `python3 scripts/artifacts.py restore ffmpeg-811-linux-software-fate --from release`. All five downloaded files matched the originals. [Linux evidence archive](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/ffmpeg-811-linux-software-fate-20261117.tar.gz)

## What remains in C

In the 481-package build, 1,435 of the 2,091 original C compilation units used only unchanged upstream source inputs. A Clang comparison found 17,205 primary-file function bodies identical to stock after preprocessing. Some of these functions call Surface workers. Regenerating exports and following archive members through linker maps traced 1,557 checked worker entries into the three binaries. Neither unit count nor function count measures the percentage of the port complete. [Definition audit](../../definition-audit.md)

Some later components passed their own public-media comparisons. Other drafts still need bindings or a combined product run. These include the combined Vorbis codec, JPEG 2000 tile and image orchestration, V360 configuration, waveform registration, HLS/DASH sessions and MPEG picture-level motion control. Resume from the individual subsystem commits. The whole-application performance comparison remains open.

## Reproduce the observations

From the Vive repository root, restore the evidence with:

```sh
python3 scripts/artifacts.py restore ffmpeg-811-surface-functional-checkpoint --from release
```

The [private release archive](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/ffmpeg-811-surface-functional-checkpoint-20261117.tar.gz) contains the two M5 verdict lists, source inputs, checked-worker and link records, public API comparisons, and the larger build's errors. The download was restored independently and all 43 member paths and contents compared with the originals. The [build guide](../../upstream/media.md) describes the registered FFmpeg build. Use its configured build directory and the upstream FATE sample tree to repeat the suite.

```sh
make -C "$BUILD" -j"$JOBS" ffmpeg ffprobe ffplay
make -C "$BUILD" -j"$JOBS" SAMPLES="$SAMPLES" fate
```
