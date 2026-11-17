# Audio emphasis

The checked filter implements the Columbia, EMI, BSI, RIAA, CD, 50/75 µs FM,
and 50/75 µs KF curves in production and reproduction modes. The first seven
designs cascade a low-pass section with a 1 kHz-normalized transfer function.
The two KF curves use a high shelf. Each channel retains the two delay states
for each section across frames and option changes.

FFmpeg owns its option registry, planar double frames and slice executor.
Surface designs the coefficients, applies the selected sections, handles frame
custody, and refreshes a live command without resetting established histories.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.emphasis.build stock --archive /path/to/ffmpeg.tar.gz --out /tmp/emphasis
python3 -m avfilter.emphasis.build vive --archive /path/to/ffmpeg.tar.gz --out /tmp/emphasis
python3 -m avfilter.emphasis.check /tmp/emphasis/stock/ffmpeg /tmp/emphasis/vive/ffmpeg
make -C /tmp/emphasis/vive fate-filter-aemphasis-50fm fate-filter-aemphasis-75kf
```

With FFmpeg 8.1.1, the comparison passed on Apple M5 Max and Intel Xeon Platinum
8573C. Each host matched 40 outputs, 1,248 frame records and three refusals.
Both stock and selected builds passed both upstream FATE targets on both hosts.
The registered selected object imported all six checked roots on each machine.
