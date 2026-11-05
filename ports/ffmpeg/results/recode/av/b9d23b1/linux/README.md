# Linux two-stream MPEG-4 and PCM recode

On this Linux host, the checked command took 5.13 ms against stock FFmpeg’s 5.81 ms on the nine-picture input. The median paired wall ratio was 0.999 on the 96-picture input and 1.021 on the 72-picture input. **All three checked outputs omitted Matroska Segment Duration.** Their encoded video and audio packets, packet clocks, displayed YUV and authored PCM matched stock. These timings apply to the released `b9d23b1` executable with that container difference.

| Input | Stock wall, ms | Vive wall, ms | Paired Vive/stock wall [IQR] | Paired Vive/stock child CPU [IQR] |
| --- | ---: | ---: | ---: | ---: |
| 48×32, 9 pictures | 5.815 | 5.133 | 0.889 [0.838, 0.907] | 0.832 [0.807, 0.850] |
| 320×192, 96 pictures | 57.553 | 57.996 | 0.999 [0.958, 1.036] | 0.956 [0.918, 0.983] |
| 640×360, 72 pictures | 148.382 | 151.025 | 1.021 [0.999, 1.055] | 0.986 [0.967, 1.013] |

Each wall or CPU ratio divides Vive by stock in the same block. The table gives the median and the observed inclusive 25th and 75th percentiles of 24 paired ratios per input. The quartiles describe variation across observed pairs. Stock took longer in all 24 short pairs, 12 medium pairs and seven large pairs. The 54 independently recomputed medians, quartiles and order summaries agreed with the producer to within 1.2 × 10⁻¹⁶. [Ordered observations](rows.tsv) · [Child receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/ports/ffmpeg/results/recode/av/b9d23b1/linux/runs.jsonl) · [Producer’s summary](summary.json)

## Qualification before timing

The timed commands selected the first video and first audio stream from the same Matroska file, encoded the video as MPEG-4 with two B-frames, GOP 12 and quantizer 3, and copied mono 48 kHz S16LE PCM. Both programs read to natural EOF. The short streams ended together. Medium’s audio was input stream 0, began at 73 ms and ended before video. Large’s video ended before audio. [Input and stock packet records](admission/stock.json)

| Input | Video rate | Video packets | PCM packets | PCM samples | Output video bytes | Output PCM bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Short | 24 | 9 | 5 | 18,000 | 13,619 | 36,000 |
| Medium | 24000/1001 | 96 | 36 | 144,017 | 4,568,193 | 288,034 |
| Large | 25 | 72 | 40 | 159,991 | 12,934,530 | 319,982 |

Before timing, stock FFmpeg/FFprobe reopened the input, saved stock output and candidate output on the same host. The gate compared selected stream fields, ordered packet extents, flags and clocks with and without FFprobe timestamp filling, all elementary packet bytes, display order, 33,751,296 decoded YUV bytes, and 322,008 authored PCM samples. Each timed executable used the same input and `-` output protocol as the corresponding gate. The timed outputs themselves went to the null device. [Public admission](admission/public.json) · [Public command receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/ports/ffmpeg/results/recode/av/b9d23b1/linux/admission/public-commands.jsonl)

The diagnostic build also checked the 258 pre-mux stream/PTS/DTS/duration/size tuples against stock. The comparison preserves order within each stream. The retained timing-corpus gates recorded 57 successful subprocesses each. The public output gate finished at 18:14:43.594635 UTC, the diagnostic output gate at 18:14:57.150095, and the trace-enabled diagnostic gate at 18:15:14.160800. Only the final gate enabled diagnostic tracing. [Pre-mux rows extracted from original stderr](admission/premux.tsv) · [Diagnostic trace result](admission/diagnostic-trace.json) · [Trace subprocess receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/ports/ffmpeg/results/recode/av/b9d23b1/linux/admission/diagnostic-trace-commands.jsonl) · [Output-only diagnostic receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/ports/ffmpeg/results/recode/av/b9d23b1/linux/admission/diagnostic-commands.jsonl)

The independent release suite used a smaller three-fixture corpus across ordinary public, diagnostic, ASan/UBSan public and ASan/UBSan diagnostic builds. Each build completed 92 commands and each media check completed 56 subprocesses, including two expected refusals. The diagnostic profiles exercised successful drain, third-write refusal and full-slot cancellation. The six third-write partial outputs held exactly the first two PCM packets in both reopened clock views. The codec libraries lay outside the client sanitizer instrumentation. The later oracle at `e6ad365` strengthened refusal attribution and retained separate positive and denial outputs. The executable still came from `b9d23b1`. [Release gate](admission/release.json) · [Independent physical-media review](admission/release-media-review.json)

## Container duration found after timing

The pre-timing comparison inspected streams and packets without requesting `ffprobe -show_format`. An offline parse of the retained Linux captures later found that each checked output was 11 bytes shorter than stock. The original Segment Info bytes show stock wrote Duration (`0x4489`) of 375, 4,003 and 3,333 ticks respectively, with a 1 ms tick. Vive omitted the element in all three files. Separate FFprobe reads reported 0.375, 4.003 and 3.333 seconds for stock and no format duration for Vive. These observations describe the captured nonseekable outputs. [Original Segment Info bytes and file lengths](container/duration.json) · [Six FFprobe receipts](container/probe.json)

## Machine and measurement boundary

The application was `b9d23b1eea1487a30895d9713829ff247cdb302d`, built with Core `07ba3363cd5da14675a82a273c0977d19c17fa09` and Ubuntu Clang 18.1.3. Both FFmpeg builds used 8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The public app linked the retained Linux hybrid libraries. Their original callback source was `3a706b67`, callback compiler `4f008859`, and post-open image2 patch `ebfb94e4`. An earlier byte-level review mapped these callbacks to `0316e104`. [Build configuration and actual public link](admission/release-provenance.json) · [Library correspondence](../../../parallel/c2be66d/linux/library-comparison.json)

The host ran Linux 6.2.0-1019-azure x86-64, glibc 2.39 and Python 3.12.13 on an Intel Xeon Platinum 8573C. Both timed processes used Linux `taskset -c 76,78` on physical cores 38 and 39. Their SMT siblings 77 and 79 were reserved and idle by team coordination. The shared host allowed other activity. Each process requested one video decoder thread and one video encoder thread. [Host and affinity](environment.json) · [Run metadata](metadata.json) · [Per-input argv](commands.json)

The timing interval on 2026-10-26 was **18:15:28.840767–18:15:39.160051 UTC**, after one excluded warmup per arm and input. The runner shuffled input order within each block and used 12 stock-first and 12 Vive-first pairs per input. All 144 measured and six warmup processes exited zero with empty stderr. Wall time ran from before spawning the `taskset` child until it exited and stderr was read, including startup, demux, codecs, PCM copy, mux/trailer, close and join. Child CPU is user plus system time across threads. This experiment cannot attribute the wall difference to a particular codec, queue, compiler, or mux operation. [Recorded interval](interval.json) · [As-run timing code](run.py)

## Reproduction

From the repository root, `python3 ports/ffmpeg/results/recode/av/b9d23b1/linux/verify.py` independently checks the archived ordering, process receipts, paired figures, original gate reports, pre-mux rows and six container headers. The TSV, child receipt JSONL, interval and producer summary retain their original bytes. Other retained commands replace host-local absolute paths with variables. The public and untraced diagnostic gates used an earlier output-only version of the gate script. The preserved trace-enabled version adds the optional trace environment and comparison. [Portable admission script](admit.py)

To run a new cohort on Linux, choose a new scratch directory, set `STOCK`, `VIVE` and `HOOKS` to the matching binaries, keep the stock `ffprobe` alongside `ffmpeg`, and choose two available physical cores for `CPUS`. The input constructor, inspectors and stock controls are the same functions used on f89. The portable admission script adds explicit fixture and reference paths. The original runner’s seed is 20261031.

```sh
REC=ports/ffmpeg/results/recode
LINUX="$REC/av/b9d23b1/linux"
REV=b9d23b1eea1487a30895d9713829ff247cdb302d
mkdir -p "$SCRATCH"
python3 "$REC/bench.py" --stock "$STOCK" --fixtures "$SCRATCH/video" --prepare
python3 "$REC/av/bench.py" --stock "$STOCK" --fixtures "$SCRATCH/video" \
  --work "$SCRATCH/av" --gate "$SCRATCH/stock.json"
python3 "$LINUX/admit.py" --stock "$STOCK" --candidate "$VIVE" --revision "$REV" \
  --fixtures "$SCRATCH/av" --reference "$SCRATCH/stock.json" --output "$SCRATCH/public"
python3 "$LINUX/admit.py" --stock "$STOCK" --candidate "$HOOKS" --revision "$REV" \
  --fixtures "$SCRATCH/av" --reference "$SCRATCH/stock.json" --trace --output "$SCRATCH/hooks"
python3 "$LINUX/run.py" --stock "$STOCK" --vive "$VIVE" --revision "$REV" \
  --fixtures "$SCRATCH/av" --admission "$SCRATCH/hooks/gate.json" \
  --cpus "$CPUS" --output "$SCRATCH/timing"
```
