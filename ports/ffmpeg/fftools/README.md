# FFmpeg command-line option groups

For operations after option parsing, start with the [command guide](../README.md#find-a-command-or-component). These registered parser callbacks classify and apply options; they do not implement the codec or container selected by an option.

The actual FFmpeg executable calls checked Vive to classify each argument and decide whether to open an input group, close an output group, consume a value, set a flag or reject the command. Vive implements the single-argument lifetime of `--`, optional exit arguments, negated boolean options, file-backed keys and stream specifiers. FFmpeg supplies its configured option tables and AVOption dictionaries and owns the allocated groups. Windows argument conversion and the execution of an option's native callback remain upstream.

`parse_optgroup` also calls Vive. It walks the recorded options in order, checks the input or output group against each option's flags, and stops at the first rejected write. The adapter reads flags from FFmpeg's configured option table, emits its diagnostics and calls its typed setter. A misplaced input-only option on an output is rejected before the next setter runs. A missing file-backed value leaves the existing output untouched, even with `-y`.

The selected 8.1.1 build and an independently relinked stock tool matched on 34 argument cases and six PCM commands. Each argument case compares the complete grouping trace and exit status. The media commands also compare the bytes from files and pipes, multiple inputs, multiple outputs and a filename beginning with a dash. The same commands passed with ASan and UBSan on the checked code and actual `cmdutils.o`. The pinned stock libraries in that control use their normal build flags. [Case-by-case results](results.json)

Changing the checked `--` branch made the real tool reject a filename that stock accepts. Limiting libavutil allocation after group initialization forced the real `add_opt` and `finish_group` error paths. Both returned the same allocation error and exit status 244 as stock. The `fftools/cmdutils.o` in the configured checked build imports both `vive_ff_cli_key` and `vive_ff_cli_split`. Its paired stock object imports neither.

On Linux, application source `84baa650` and Core `e7c2ebc4` reproduced the argument and media cases and matched stock in all nine option-application cases, in optimized and sanitized builds. Both allocation refusals also matched in independently sanitized stock and checked objects. The optimized object imports `vive_ff_cli_apply` as well as the two grouping functions. Changing only the group's scope decision made FFmpeg accept an input-only option on an output and write 2,048 PCM bytes. Stock exited 234 before writing any bytes. [Option-application traces and build details](group-results-linux.json)

To reproduce from a pinned stock build, set `STOCK` to its build directory, `NATIVE` to the Core compiler and `WORK` to an empty output directory. This recompiles one original FFmpeg translation unit and relinks the real executable with the stock codec and tool objects.

```sh
python3 ports/ffmpeg/fftools/build.py --stock-build "$STOCK" --native-c "$NATIVE" --out "$WORK/checked"
python3 ports/ffmpeg/fftools/build.py --stock-build "$STOCK" --native-c "$NATIVE" --out "$WORK/san" --sanitize
python3 ports/ffmpeg/fftools/build.py --stock-build "$STOCK" --native-c "$NATIVE" --out "$WORK/marker" --mutate-marker
python3 ports/ffmpeg/fftools/build.py --stock-build "$STOCK" --native-c "$NATIVE" --out "$WORK/scope" --mutate-scope
for kind in stock checked; do
  python3 ports/ffmpeg/fftools/build.py --stock-build "$STOCK" --native-c "$NATIVE" \
    --out "$WORK/alloc-$kind" --sanitize --allocation-control "$kind"
done
python3 ports/ffmpeg/fftools/check.py --stock "$STOCK/ffmpeg" --checked "$WORK/san/ffmpeg" \
  --mutant "$WORK/marker/ffmpeg" --scope-mutant "$WORK/scope/ffmpeg" \
  --allocation-controls "$WORK/alloc-stock/ffmpeg" "$WORK/alloc-checked/ffmpeg" \
  --report "$WORK/results.json"
```

The combined release builder also applies `ffmpeg.patch` and configures `--enable-libvive-fftools`. The separate standalone `vive-ffmpeg` command currently dispatches its supported container and codec profiles through their own handlers. [Combined builds](../upstream/media.md)

## FFprobe and FFplay

These tools share a flat argument list. Their checked loop passes each option to FFmpeg's configured setter, advances over exactly the value it consumed, and calls the tool's input callback for a filename. The first `--` makes every remaining argument a filename. FFmpeg's grouped command uses its own single-argument escape rule.

Build the registered program with `build.py --tool ffprobe` or `--tool ffplay` against its corresponding stock build. `flat_check.py` compares a real PCM WAVE file, stdin and a file named `-version`. With `--mutate-flat-marker`, the checked parser prints the program version instead of reading that file. The FFplay comparison uses SDL dummy devices and `SDL_SHUTDOWN_DBUS_ON_QUIT` so SDL releases its process-global D-Bus state with leak detection enabled.
