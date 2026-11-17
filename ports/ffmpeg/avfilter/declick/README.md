# Impulse and clipping repair

FFmpeg registers `adeclick` and `adeclip` over planar binary64 audio. Both restore a damaged window by fitting an autoregressive model and solving for the missing samples. `adeclick` selects prediction residuals above a threshold and joins short bursts. `adeclip` finds sustained clipping from the highest occupied amplitude bin.

[solver.vive](solver.vive) fits the model with Levinson–Durbin recursion and solves the reconstruction system with LDL factorization and forward/back substitution. [samples.vive](samples.vive) selects the damaged samples, applies repairs allowed by the filter timeline, and carries the overlap between windows. [window.vive](window.vive) derives the window geometry and combines the rectangular windows through FFmpeg's real FFT. [frame.vive](frame.vive) owns frame custody, queued input, timestamps, repair totals and EOF draining. The native adapter binds AVFrames, audio FIFOs, allocations, the slice executor, FFT calls and AVOption/log I/O.

Build both executables against the pinned FFmpeg 8.1.1 source archive. From the repository root, run

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.declick.build stock --out /tmp/declick --archive /path/to/ffmpeg.tar.gz
python3 -m avfilter.declick.build vive --out /tmp/declick --archive /path/to/ffmpeg.tar.gz
python3 -m avfilter.declick.check /tmp/declick/stock/ffmpeg /tmp/declick/vive/ffmpeg --native
```

The CLI check compares PCM, FRAMECRC timestamps, repair counts and option errors. It includes a real residual-threshold tie, clipped spans, clean signals, disabled intervals, nonfinite samples, six-channel slice execution, overlap-add and overlap-save. Add `--samples /path/to/fate-suite` to exercise two upstream recordings. The direct libavfilter check compares both plane payloads, frame lengths, reconstructed PTS and held input frames in all four floating-point rounding modes.

The filter algorithms derive from Paul B Mahol’s 2018 `libavfilter/af_adeclick.c` under [LGPL 2.1 or later](../../upstream/licenses/COPYING.LGPLv2.1).
