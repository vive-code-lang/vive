# FFmpeg progress and stream maps

[progress.vive](progress.vive) decides when FFmpeg emits its terminal and
`-progress` records. It takes a snapshot of counters, calculates frame rate,
bitrate, speed and elapsed time, and tracks the first PTS when `-copyts` is
active. The terminal and AVIO outputs use the same snapshot.
[maps.vive](maps.vive) walks each input and output and reports how stream
copy, codec selection, filter graphs and attachments connect them.

The private fixture supplies the same timestamps to stock and checked FFmpeg
and compares the actual terminal and AVIO bytes. The command test reads real
progress files and pipes. It compares media bytes and the final record,
allowing the elapsed time, frame rate, speed and number of periodic reports
to vary with scheduling.

Follow the [command test setup](../README.md#prepare-command-tests) to set `STOCK` and `WORK`.

```sh
CHECKED="$WORK/command_report"
python3 ports/ffmpeg/fftools/qualify.py --stock-build "$STOCK" --out "$CHECKED" ffmpeg_command_report
python3 ports/ffmpeg/fftools/command_report/check.py "$STOCK/ffmpeg" "$CHECKED/ffmpeg"
python3 ports/ffmpeg/fftools/command_report/check_native.py "$STOCK" "$CHECKED"
```
