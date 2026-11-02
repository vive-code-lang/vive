# MPEG-4 recoder threads on Darwin

This study runs the public FFmpeg 8.1.1 recode command and observes its decoder and encoder workers. The default fixture is the original 320×192, 96-picture MPEG-4 Matroska stream. Every command requests one thread from each codec. Stock's normal command can still schedule the decoder and encoder concurrently, while the a096baad8 serial driver handles both stages on one thread. The later c2be66d2f capacity-one driver and 9e5bd7eff hflip driver are separate comparisons. The hflip reference applies the same filter to stock FFmpeg. [Original observer and timing](../../../../ports/ffmpeg/results/recode/diagnostics/README.md) · [Capacity-one driver](../../../../ports/ffmpeg/results/recode/parallel/README.md) · [Hflip builds](../../../../ports/ffmpeg/results/recode/hflip/9e5bd7e/macos/builds.md)

Run the bounded study on macOS with the original stock and public client products. Two rounds reverse the arm order. The stock ffprobe must be beside stock ffmpeg. The runner uses the primary checkout’s release cache and prepared left-sited input when available. If the selected input is absent, the runner generates that cohort with the original Y4M generator and stock MPEG-4 encoder. A restored SDK or fixture can be supplied by absolute path.

```sh
./benchmarks/bench study ffmpeg-recode-thread-overlap --artifacts /tmp/vive-recode-threads
./benchmarks/bench study ffmpeg-recode-thread-overlap --profile serial --cohort large --rounds 4 \
  --stock "$STOCK" --serial "$SERIAL" --input "$FIXTURES/large.mkv" \
  --artifacts /tmp/vive-large-recode-threads
```

Use `--profile parallel` or `--profile hflip` to select a single later control. The matching product revisions are a096baad8cf1b459545ac04a481d6772cadd0fe6 for serial, c2be66d2fd9df4b24655e6d41ffdbdf43d6b28b3 for parallel, and 9e5bd7eff6890479ecba83b62c3e1c100e28e1a7 for hflip. Their original receipts identify Core 07ba3363c and FFmpeg 239f2c733. [Serial build and qualification](../../../../ports/ffmpeg/results/recode/checked/README.md) · [Parallel receipt](../../../../ports/ffmpeg/results/recode/parallel/c2be66d/bench.json) · [Hflip receipt](../../../../ports/ffmpeg/results/recode/hflip/9e5bd7e/macos/bench.json)

Before collecting clocks, the receiver compares the stream profile, codec extradata, packet clocks, flags, boundaries, compressed bytes and all decoded YUV420P planes against the matching stock command. It then runs each ordinary command to a null sink and retains the child's wall, user and system time in `process.tsv`. Separate invocations use the original Darwin `proc_pidinfo` observer. The roughly 4 ms snapshots retain cumulative thread user and system CPU time, run state and process-local thread ordinals in `threads.tsv`. The observer computes combined decoder/encoder CPU only when both threads have identifiable names. Its shared window spans the first and last snapshots containing both threads. A checked worker with an empty name remains unnamed.

The original Darwin thread experiment used the larger 640×360, 72-picture fixture. Its 608 thread observations across four stock/serial pairs showed six live stock threads and one live serial thread. Stock's decoder and encoder accumulated 1.688–1.701 CPU seconds per shared wall second. The separate 216 uninstrumented process observations measured the complete recode, isolated decode and isolated encode across three inputs. On the large input, stock took 126.20 ms wall and 185.59 ms child CPU, and serial took 193.89 ms wall and 182.48 ms child CPU. [Thread observations](../../../../ports/ffmpeg/results/recode/diagnostics/m5-threads.tsv) · [Thread windows](../../../../ports/ffmpeg/results/recode/diagnostics/m5-threads.json) · [Process clocks](../../../../ports/ffmpeg/results/recode/diagnostics/m5.tsv)

The Linux Xeon study generated its own inputs and recorded 192 uninstrumented invocations on one or two distinct physical cores. Its median paired serial/stock wall ratios were 0.957 and 1.506 for medium, and 0.977 and 1.619 for large. Its separate Linux role snapshots use kernel ticks. The `--history` command reads all three archived measurements on any supported host. [Linux command, topology and replay](../../../../ports/ffmpeg/results/recode/diagnostics/linux/README.md) · [Linux raw clocks](../../../../ports/ffmpeg/results/recode/diagnostics/linux/rows.tsv)

```sh
./benchmarks/bench study ffmpeg-recode-thread-overlap --history
```

On the 2026-11-02 M5 Max replay, all five commands produced 96 qualified pictures. The unfiltered products matched 4,561,923 compressed bytes, and the filtered products matched 4,381,329. In the two unfiltered stock observations, the named workers accrued 1.689 and 1.701 CPU seconds per shared wall second. The checked serial command had one live thread. The capacity-one and hflip commands each had two unnamed live threads. The ten separate ordinary-process clocks had median wall times of 54.08 ms for stock, 80.91 ms for serial and 53.52 ms for parallel. Stock hflip took 53.92 ms and checked hflip took 55.61 ms. [Fresh receipt](results/m5.json) · [Process rows](results/process.tsv) · [Thread rows](results/threads.tsv)
