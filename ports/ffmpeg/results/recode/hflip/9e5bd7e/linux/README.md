# Checked MPEG-4 recoding with horizontal flip on Linux

On two physical Xeon cores, the filtered Vive command took **0.818× stock FFmpeg elapsed time** at 48×32, **0.949×** at 320×192 and **0.990×** at 640×360. The middle half of the large-input ratios spans parity. Every command decoded compressed pictures, flipped each Y, U and V row, re-encoded MPEG-4 with B pictures, and wrote Matroska. These timings include process launch, file reads, the complete pipeline and teardown.

| Pictures | Stock wall / CPU ms | Vive wall / CPU ms | Vive / stock wall [P25, P75] | Vive / stock CPU [P25, P75] | Vive wall lower |
| --- | ---: | ---: | ---: | ---: | ---: |
| 48×32 × 9 | 6.073 / 6.298 | 4.903 / 4.919 | 0.818 [0.802, 0.831] | 0.781 [0.764, 0.800] | 24/24 |
| 320×192 × 96 | 62.645 / 102.557 | 58.153 / 96.611 | 0.949 [0.876, 0.973] | 0.946 [0.924, 0.967] | 21/24 |
| 640×360 × 72 | 155.998 / 260.703 | 155.263 / 256.280 | 0.990 [0.958, 1.013] | 0.989 [0.962, 1.005] | 14/24 |

Absolute cells are medians of 24 fresh processes. Each ratio divides the Vive observation by stock’s observation in the same block and input. Brackets are the inclusive 25th and 75th percentiles of these ratios. The Linux study recorded IQRs and did not estimate confidence intervals. Independent reconciliation found 144 rows, 72 complete pairs and 12 stock-first and 12 Vive-first rounds for each input. The corresponding paired wall-time savings were 1.116, 3.112 and 1.562 ms. [Ordered raw observations](rows.tsv) · [Absolute and paired statistics](summary.json)

## What ran before timing

The four-profile application oracle and the three exact timed-fixture checks below both passed before warmup.

- The benchmark’s independent fixture check decoded each input to YUV420P, reversed every row of each component plane in Python, and compared every result byte with the stock registered `hflip` filter. These three even-sized inputs contained 177 pictures. Both complete commands then matched on stream fields, filled and unfilled packet clocks, codec extradata, individual MPEG-4 packet bytes and decoded pixels. All 12 preparation/comparison commands exited successfully. The six recode commands in that gate equal the timed argv after removing the `taskset` prefix. [Pre-timing gate and original statuses](admission.json) · [Helper and command checks](helper-map.json)
- On a separate natural/capped corpus, each of four release, diagnostic and client-sanitized profiles passed 12 filtered and 12 default cases. Each filtered profile matched Linux stock across 90 pictures, 10,155 encoded payload bytes and 829,440 decoded bytes. The default profile also matched over 90 pictures, with 10,099 encoded bytes. The zero-cap filtered output was 610 bytes and had the same ffprobe rejection as stock. Each filtered diagnostic followed all 90 frame shells and their newly owned planes, including 60 encoder retries. The prebuilt FFmpeg and callback archives were outside client instrumentation. [Original filtered report](filtered-results.json) · [Original default report](unfiltered-results.json) · [Build, fault and process review](functional-review.json)

The native probe held decoder frame references through a real allocation refusal on picture four. It compared the source data and buffer identities before and after the refusal and after successful filtering. Both ordinary and sanitized probes completed 29 pictures, including 25 subsequent pictures after refusal and one delayed picture. Both checked all three negative strides on a 97×65 frame. The wrapper retained the structured outcomes in the filtered report. It did not save independent stdout/stderr files for those two probe executions. [Native probe source](../../../../../recode/hflip_frame_check.c)

The two diagnostic third-write refusals each followed two successful writes. Each rejected write ordinal 3, produced one write error, canceled once, released all nine acquired handles and finished both workers with a decoder join. No later write or encoder flush was observed. The original Linux runs recorded 376 filtered subprocesses and 439 default ones, including their expected failures. An independent review checked the saved traces and scanned 164 logs for sanitizer/runtime diagnostics. A subsequent oracle-only change at `d86dbabb76af15b3ac3ac39e78e2954161f6dca8` strengthened the third-write check. The executables in this study came from `9e5bd7e`. [Checker/source correspondence](oracle-d86-map.json)

## Source, machine and interval

The production application was `9e5bd7eff6890479ecba83b62c3e1c100e28e1a7`, compiled with Core `07ba3363cd5da14675a82a273c0977d19c17fa09`. Its four Linux builds completed 368 commands, with 44 generated C units per profile matching the preceding two-worker release. FFmpeg 8.1.1 was pinned to `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The original Linux hybrid came from source `3a706b671ac88f1f662216808af63671bb4c86a1`, callback compiler `4f0088599786dac617866c53603416c915ac46da` and the post-open image2 repair. An earlier source and archive audit mapped that retained build to the `0316e104` callback implementation and the `ebfb94e4` image2 patch. [Original Linux library correspondence](../../../parallel/c2be66d/linux/library-comparison.json)

The host ran Linux 6.2.0-1019-azure x86-64, glibc 2.39, Ubuntu Clang 18.1.3 and Python 3.12.13 on an Intel Xeon Platinum 8573C. Both commands requested one thread per codec and ran on logical CPUs 72 and 74, physical cores 36 and 37 on socket 0, NUMA node 1. The team reserved their SMT siblings 73 and 75. Other host processes could still use those CPUs. [Hardware and placement](metadata.json)

The timed interval was **16:59:11.723670–16:59:22.575589 UTC on 2026-10-26**, after one warmup per executable and input. The runner randomized cases and arm order with seed 20261031. It measured elapsed time around each fresh `taskset` child. CPU is the child’s user plus system time over all its threads. Both commands wrote nonseekable Matroska stdout to the null device. A nonzero exit raises before the runner can write a timing row. All 144 rows and the interval-end record were written, although timed return codes were not saved separately. [Recorded UTC interval](interval.json) · [Exact timed argv](commands.json) · [Runner](run.py)

## Replay

Use the stock and ordinary checked executables built from the revisions above. The full [filtered application checker](../../../../../recode/hflip_check.py) also needs the diagnostic and sanitizer profiles. Set `STOCK` and `VIVE` to executable files and choose a new `SCRATCH` directory. Choose two available physical cores on your host; the original mask was `72,74`.

```sh
REC=ports/ffmpeg/results/recode
LINUX="$REC/hflip/9e5bd7e/linux"
mkdir -p "$SCRATCH"
python3 "$REC/bench.py" --stock "$STOCK" --fixtures "$SCRATCH/fixtures" --prepare
python3 "$LINUX/admit.py" --stock "$STOCK" --vive "$VIVE" \
  --fixtures "$SCRATCH/fixtures" --output "$SCRATCH/admission"
python3 "$LINUX/run.py" --stock "$STOCK" --vive "$VIVE" --fixtures "$SCRATCH/fixtures" \
  --cpus 72,74 --output "$SCRATCH/timing"
python3 "$LINUX/summary.py" "$SCRATCH/timing/rows.tsv"
```

The published TSV, UTC interval and both original application reports preserve the producer’s bytes. The fixture manifest is byte-identical to the previously published Linux corpus. Paths in the archived argv and admission records were replaced with `$STOCK`, `$VIVE`, `$FIXTURES` and `$CAPTURES`. The portable timing runner adds only the optional CPU mask. The admission runner loads the repository’s shared helper. Its measured copy differed only inside an unused qualification function; the command, imported media examiner and fixture definitions agree. [Fixture manifest](../../../parallel/c2be66d/linux/fixtures.json) · [Pre-timing checker](admit.py) · [Offline calculation](summary.py)
