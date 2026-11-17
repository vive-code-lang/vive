# Audio expressions

`aevalsrc` generates audio from channel expressions. `aeval` evaluates each
output channel against the current samples from every input channel.
[expressions.vive](expressions.vive) splits the list and negotiates the
output layout. It can repeat the final expression to fill an explicit layout.
Each channel gets its own parsed AVExpr and preserves its expression state
across frames.

[samples.vive](samples.vive) supplies the sample index, sample rate and time.
It captures all inputs before evaluating an output and implements `val(ch)`.
[frames.vive](frames.vive) owns frames and handles demand, duration rounding,
EOF and downstream status. The filters keep FFmpeg's public expression API
and its AVOption, frame storage and layout interfaces.

The checked channel lookup clamps large indices to the last input. An index
that truncates below zero produces NaN. FFmpeg 8.1.1 indexes outside its
input channel array for such a value. A list containing just separators has
no expression to repeat. Surface rejects it with an invalid-argument error.
FFmpeg 8.1.1 can dereference a missing expression for this input.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.expression_audio.build stock --out /tmp/aeval --archive ffmpeg.tar.gz
python3 -m avfilter.expression_audio.build vive --out /tmp/aeval --archive ffmpeg.tar.gz
python3 -m avfilter.expression_audio.check /tmp/aeval/stock/ffmpeg /tmp/aeval/vive/ffmpeg
```

The comparison exercises channel remapping and repetition, stateful
expressions, missing and shifted timestamps, timeline bypass, and duration
overflow through public filter graphs. It compares PCM bytes and FRAMECRC
records and checks the defined result for a negative channel index.
