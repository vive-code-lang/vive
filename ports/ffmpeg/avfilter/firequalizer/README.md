# FIR equalizer

`firequalizer` builds an audio filter from a gain expression. For example,
this curve keeps frequencies through 1 kHz at unity and attenuates higher
frequencies by 12 dB. The filter expects planar binary32 samples.

```sh
ffmpeg -i input.wav -af "firequalizer=gain='if(lte(f,1000),0,-12)'" output.wav
```

The [gain table](gain_table.vive) implements the `entry`, `gain_interpolate`
and `cubic_interpolate` expression functions. The [kernel designer](design.vive)
samples the expression over frequency, applies the chosen window and builds a
linear- or minimum-phase response. A runtime `gain` or `gain_entry` command
publishes the new response after every requested channel succeeds.

[Convolution](convolution.vive) keeps two overlapping blocks for each channel.
With `fft2` it can transform two real channels together. [Frame handling](stream.vive)
accounts for the filter delay in output timestamps and drains the remaining
impulse after the last input frame. FFmpeg supplies AVExpr, AVTX, frame
allocation, channel layouts and file output for the optional response dump.

Run the stock comparison from the repository root with the pinned FFmpeg archive.

```sh
export PYTHONPATH=ports/ffmpeg
for mode in stock vive; do
  python3 -m avfilter.firequalizer.build "$mode" --archive "$FFMPEG_ARCHIVE" --out "$BUILD"
done
python3 -m avfilter.firequalizer.check "$BUILD/stock/ffmpeg" "$BUILD/vive/ffmpeg"
```
