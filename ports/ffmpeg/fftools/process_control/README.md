# FFmpeg process control

[control.vive](control.vive) selects signal registrations and terminal modes,
handles Windows console events, polls keyboard or pipe input and reports CPU
and elapsed benchmark deltas. The C adapters provide process globals, platform
structures, system calls and variadic formatting.

The AVIO interrupt callback and the fourth-signal decision use separate
scalar returns. Neither checked procedure calls a library. The native handler
retains FFmpeg's terminal restoration, write to standard error and hard
`exit(123)`.

[check_native.py](check_native.py) delivers four real SIGINTs to a running
child before and after transcode initialization. It exercises a PTY, the
signal registration order, variadic benchmark messages and a controlled Win32
console API. On Darwin it also runs FFmpeg's Linux registration path through
the host's POSIX `sigaction` API. [check.py](check.py) compares actual media
and the benchmark phases emitted by the two executables.

Follow the [command test setup](../README.md#prepare-command-tests) to set `STOCK` and `WORK`.

```sh
CHECKED="$WORK/process_control"
python3 ports/ffmpeg/fftools/qualify.py --stock-build "$STOCK" --out "$CHECKED" ffmpeg_process_control
python3 ports/ffmpeg/fftools/process_control/check.py "$STOCK/ffmpeg" "$CHECKED/ffmpeg"
python3 ports/ffmpeg/fftools/process_control/check_native.py "$STOCK" "$CHECKED"
```
