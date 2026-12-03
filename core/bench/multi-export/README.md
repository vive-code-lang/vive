# Export several native functions from one source

`nativeC export-many` checks a source program once and emits one C translation unit per requested symbol. From the repository root with the [pinned Lean toolchain](../../README.md#try-it), fetch the pinned FFmpeg source, build the compiler and export the two G.711 workers.

```sh
./benchmarks/bench inputs ffmpeg
./dev build nativeC
core/.lake/build/bin/nativeC export-many ports/ffmpeg/g711.vive /tmp/vive-g711 \
  decode_mulaw vive_decode_mulaw encode_mulaw vive_encode_mulaw
```

This writes `vive_decode_mulaw.c` and `vive_encode_mulaw.c`. Each has the same bytes as the corresponding `nativeC export` output and can be compiled independently. System entries retain their word-buffer ABI checks. Each typed-storage entry specializes from the original checked program and authorizes its reachable foreign leaves against the supplied `--trust-foreign-module FILE` options. Entries that need different grants can use separate invocations.

The compiler can specialize and emit independent entries concurrently. It reads the results in request order, so the first invalid entry supplies the diagnostic even if another task finishes first. It checks every result before creating the output directory or writing any units. Symbol filenames must be distinct ignoring case so a case-insensitive filesystem can represent the entire batch. An I/O failure during the subsequent writes can leave earlier units on disk.

## Check the generated interfaces

After fetching the FFmpeg source and building `nativeC` as above, run `python3 core/bench/multi-export/check.py`. Success reports that single and batch exports match and that System ABI outcomes, error diagnostics and per-entry grants passed. For symbol selection and Rust bindings see the [native manual](../../tools/native.md). [Batch checks](check.py)

## FFmpeg export time

The [workload](ffmpeg.tsv) preserves the 44 entry points, C symbols (each uses the `vive_` prefix), declaring-module grants and call order from the two-stream FFmpeg build. There are 20 distinct full source paths. The inputs use the application from `00f9b021` and the Core standard library from `fc13a806`.

On an Apple M5 Max with Lean 4.19.0, the same compiler took a median **747 ms** for 44 single-export processes and **472 ms** for 20 grouped processes. Across eight alternating pairs, the median grouped/single elapsed ratio was **0.614**, with a range of **0.582–0.672**. The timer covers process startup, source reads, checking, C emission and writing the files on a warm filesystem. It ends before C compilation and linking. [Individual timings](m5-times.tsv)

Every grouped C file matched both the candidate’s single export and a separately built `9791ff06` control. In a separate run, a two-stream application linked against the pinned FFmpeg 8.1.1 libraries matched stock on all three authored video/PCM cases. Eight duration inputs matched on both stdout and named-file output. These are functional comparisons of the linked application.

To repeat the export measurement, set `CORPUS` to an empty directory and `OUT` to a fresh output directory. The two archives supply the workload's source inputs.

```sh
git archive 00f9b021 ports/ffmpeg | tar -x -C "$CORPUS"
git archive fc13a806 core/std core/runtime | tar -x -C "$CORPUS"
python3 core/bench/multi-export/check.py --compiler "$NATIVEC"
python3 core/bench/multi-export/bench.py --compiler "$NATIVEC" \
  --reference "$CONTROL" --source-root "$CORPUS" --out "$OUT"
```

The [focused checks](check.py) execute an admitted System entry and its refusal, compare all four G.711 exports, and reject a mixed batch when only one of its two foreign modules is authorized. They also exercise case-folded filename collisions. The CLI adds a way to schedule existing exports. The Surface lowering, source language, native ABI and foreign authority rules are unchanged.

## Scheduling independent exports

The same 44 exports across 20 source/grant groups ran under six schedules on the M5 Max. Each cell shows median warm export time. Rows vary the compiler's treatment of entries in one group. Columns vary the maximum number of source groups the build runs at once.

| Emission within a group | One group | Two groups | Four groups |
| --- | ---: | ---: | ---: |
| Serial | 483.1 ms | 253.3 ms | 138.8 ms |
| Concurrent | 434.3 ms | 221.6 ms | 123.8 ms |

The serial and concurrent compiler builds used the same `9791ff06` Core sources with the batch-export CLI from `d802ce3b`. Only per-entry scheduling differed. The 24 blocks ran every schedule once per block, with each schedule occupying each position four times. At four source workers, the median paired concurrent/serial ratio was 0.875, with an interquartile range of 0.800–0.927. The timer ends after the C files are written. Every stage's 44 C files matched a separately built single-export compiler. Another team recorded 29 functional command intervals overlapping the timing window on the shared machine. These measurements do not isolate host contention. [Individual timings](m5-schedules.tsv)

To replay, use the same `CORPUS` archives as above. Set `PARENT` and `CANDIDATE` to the serial and concurrent `nativeC` binaries and `CONTROL` to a single-export compiler with matching code generation. The runner compares output bytes after each stage, outside the timer.

```sh
python3 core/bench/multi-export/schedules.py --parent "$PARENT" \
  --candidate "$CANDIDATE" --reference "$CONTROL" --source-root "$CORPUS" --out "$OUT"
```
