# FFmpeg command-line option groups

The actual FFmpeg executable calls checked Vive to classify each argument and decide whether to open an input group, close an output group, consume a value, set a flag or reject the command. Vive implements the single-argument lifetime of `--`, optional exit arguments, negated boolean options, file-backed keys and stream specifiers. FFmpeg supplies its configured option tables and AVOption dictionaries and owns the allocated groups. Windows argument conversion and the execution of an option's native callback remain upstream.

The selected 8.1.1 build and an independently relinked stock tool matched on 34 argument cases and six PCM commands. Each argument case compares the complete grouping trace and exit status. The media commands also compare the bytes from files and pipes, multiple inputs, multiple outputs and a filename beginning with a dash. The same commands passed with ASan and UBSan on the checked code and actual `cmdutils.o`. The pinned stock libraries in that control use their normal build flags. [Case-by-case results](results.json)

Changing the checked `--` branch made the real tool reject a filename that stock accepts. Limiting libavutil allocation after group initialization forced the real `add_opt` and `finish_group` error paths. Both returned the same allocation error and exit status 244 as stock. The `fftools/cmdutils.o` in the configured checked build imports both `vive_ff_cli_key` and `vive_ff_cli_split`. Its paired stock object imports neither.

To reproduce from a pinned stock build, set `STOCK` to its build directory, `NATIVE` to the Core compiler and `WORK` to an empty output directory. This recompiles one original FFmpeg translation unit and relinks the real executable with the stock codec and tool objects.

```sh
python3 ports/ffmpeg/fftools/build.py --stock-build "$STOCK" --native-c "$NATIVE" --out "$WORK/checked"
python3 ports/ffmpeg/fftools/build.py --stock-build "$STOCK" --native-c "$NATIVE" --out "$WORK/san" --sanitize
python3 ports/ffmpeg/fftools/build.py --stock-build "$STOCK" --native-c "$NATIVE" --out "$WORK/marker" --mutate-marker
for kind in stock checked; do
  python3 ports/ffmpeg/fftools/build.py --stock-build "$STOCK" --native-c "$NATIVE" \
    --out "$WORK/alloc-$kind" --sanitize --allocation-control "$kind"
done
python3 ports/ffmpeg/fftools/check.py --stock "$STOCK/ffmpeg" --checked "$WORK/san/ffmpeg" \
  --mutant "$WORK/marker/ffmpeg" --allocation-controls "$WORK/alloc-stock/ffmpeg" "$WORK/alloc-checked/ffmpeg" \
  --report "$WORK/results.json"
```

The combined release builder also applies `ffmpeg.patch` and configures `--enable-libvive-fftools`. The separate standalone `vive-ffmpeg` command currently dispatches its supported container and codec profiles through their own handlers. [Combined builds](../upstream/media.md)
