# Linux two-stream recode with Matroska Duration

The corrected Vive command wrote the same stdout Segment Duration as stock FFmpeg on all three inputs. It also matched every video and PCM packet, both reopened timestamp views, decoded YUV and authored PCM. Its median wall time was 5.45 ms against stock’s 6.32 ms on the short input. On medium and large, the median paired wall ratios were **0.983** and **1.013**. Both observed interquartile ranges include parity.

| Input | Stock wall, ms | Vive wall, ms | Paired Vive/stock wall [IQR] | Paired Vive/stock child CPU [IQR] |
| --- | ---: | ---: | ---: | ---: |
| 48×32, 9 pictures | 6.322 | 5.445 | 0.876 [0.842, 0.888] | 0.822 [0.805, 0.836] |
| 320×192, 96 pictures | 63.539 | 62.412 | 0.983 [0.872, 1.001] | 0.963 [0.950, 0.978] |
| 640×360, 72 pictures | 159.025 | 160.619 | 1.013 [0.998, 1.032] | 0.980 [0.972, 0.994] |

Each ratio divides Vive by stock within one of 24 paired blocks per input. The brackets are inclusive 25th and 75th percentiles of the observed pairs. Vive finished sooner in 24, 15 and eight pairs respectively. This fresh run measures the complete `00f9b02` command on a shared Xeon host. Conditions also changed between runs, so subtracting the earlier timings would not isolate the cost of copying duration metadata. [Raw rows](rows.tsv) · [All 150 child receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/ports/ffmpeg/results/recode/av/00f9b02/linux/runs.jsonl) · [Summary](summary.json) · [Original b9d cohort](../../b9d23b1/linux/README.md)

## What the qualified commands produced

The producer reused the three original Linux input files and stock reference captures. Each timed command selected the first video and audio stream, re-encoded MPEG-4 with two B frames, GOP 12 and quantizer 3, copied mono 48 kHz S16LE PCM, and read to natural EOF. Medium’s audio was input stream 0 with a 73 ms offset and ended before video. Video ended first on large. The streams ended together on short. [Original stock fixture and clocks](../../b9d23b1/linux/admission/stock.json) · [Exact timed argument vectors](commands.json)

| Input | Video packets | PCM packets | Authored samples | Stock and Vive Segment Duration | Stock and Vive file bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| Short | 9 | 5 | 18,000 | 0.375 s | 50,366 |
| Medium | 96 | 36 | 144,017 | 4.003 s | 4,859,489 |
| Large | 72 | 40 | 159,991 | 3.333 s | 13,257,238 |

Before timing, the exact public and diagnostic applications each ran against all three inputs with the same program arguments and nonseekable `-` output protocol used in the timed commands. Their stdout was saved for inspection. The gates reopened both tracks and compared ordered packet extents, flags and clocks with and without FFprobe timestamp filling, all elementary packet bytes, display order, 33,751,296 decoded YUV bytes, and 322,008 authored PCM samples. The diagnostic gate also compared the 258 submitted pre-mux tuples within each stream. Both gates finished by 18:41:07.738624 UTC. [Public media gate](admission/public-media.json) · [Diagnostic media gate](admission/diagnostic-media.json) · [Checked pre-mux tuples](admission/premux.tsv) · [Public child commands](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/ports/ffmpeg/results/recode/av/00f9b02/linux/admission/public-media-commands.jsonl) · [Diagnostic child commands](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/ports/ffmpeg/results/recode/av/00f9b02/linux/admission/diagnostic-media-commands.jsonl)

Direct parsing found an 11-byte Duration element (`0x4489`) in every stock and checked header. TimecodeScale was 1,000,000 ns and FFprobe reported the same durations shown above. The Segment Info records include random Segment UIDs and CRCs. The gate compared the actual Duration bytes and preserved the complete Info bytes for inspection. An independent read of the saved Matroska blocks also matched physical packet order, presentation timestamps, all 17,516,342 compressed video bytes and all 644,016 PCM bytes against stock. Both outputs’ PCM equaled the original WAV samples. [Raw public headers](admission/public-duration.json) · [Diagnostic headers](admission/diagnostic-duration.json) · [FFprobe outputs](admission/public-ffprobe.json) · [Physical packet readback](admission/media-readback.json)

## Release and timing boundary

The application was `00f9b0215ad8bffc90def27bb54fe9c3012fb82f`, built with Core `07ba3363cd5da14675a82a273c0977d19c17fa09` and Ubuntu Clang 18.1.3. The production change copies global and selected stream DURATION hints into the output dictionaries before Matroska writes its header. All four profiles completed 92 build commands and preserved the prior 44 generated C units. The recorded public link output was the timed binary, 21,172,448 bytes. Both FFmpeg builds used 8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The stock and hybrid configurations matched the prior Linux pair. [Actual build and link](admission/build.json) · [Release checks](admission/release.json) · [Linux library correspondence](../../../parallel/c2be66d/linux/library-comparison.json)

The separate release suite checked eight inputs through both stdout and named files on all four builds. These include a positive global hint that rounds to 223 ms, invalid/zero hints, a longer unselected stream and an input with no hint. The untagged stdout legitimately omitted Duration while the seekable file finalized at 418 ms. Both diagnostic modes also exercised third-write and full-cell cancellation on known and unknown duration inputs. Sanitizer coverage applied to the linked client code. [Formal input and refusal results](admission/duration-suite.json) · [Independent release-source and physical-packet review](admission/release-review.json)

The timed interval on 2026-10-26 was **18:41:49.215691–18:42:00.477473 UTC**. The same Linux runner and seed as the historical cohort produced 12 stock-first and 12 Vive-first pairs per fixture. All 144 measured children and six excluded warmups exited zero with empty stderr. Timed children wrote stdout directly to `/dev/null`, so individual timed outputs were discarded. The physical checks above used separate pre-timing executions. [Interval](interval.json) · [Pre-timing admission](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/ports/ffmpeg/results/recode/av/00f9b02/linux/admission/pre-timing.json) · [Launch commands](launch.json) · [Exact-rational reconciliation](reconciliation.json)

Both arms used logical CPUs 76 and 78, physical cores 38 and 39 of an Intel Xeon Platinum 8573C. Their SMT siblings 77 and 79 were reserved idle. Other workloads ran on this shared host. Each arm requested one video decoder thread and one video encoder thread. Wall time includes spawn, `taskset`, startup, decoding, encoding, PCM copy, mux/trailer, output close, worker joins and teardown. Child CPU is user plus system time across threads. [Host and reservation](environment.json) · [Run metadata](metadata.json) · [Unchanged Linux timer](../../b9d23b1/linux/run.py)

## Reproduction

`python3 ports/ffmpeg/results/recode/av/00f9b02/linux/verify.py` verifies the saved gates, source ID, 144 ordered timings, 72 pairs, six excluded warmups, and reference pre-mux rows without launching any media process. The TSV, receipts, interval and summary retain their original bytes. Other records replace scratch paths with variables. [Verifier](verify.py) · [Portable gate](admit.py) · [Optional saved-media inspector](inspect_media.py)

To run a fresh cohort, use the [original Linux fixture instructions](../../b9d23b1/linux/README.md#reproduction) to build a new `$SCRATCH/av` corpus and its `$SCRATCH/stock.json`. Set `STOCK`, `VIVE`, and `HOOKS` to the matching binaries, `RELEASE` to their release admission JSON, and `CPUS` to a pair of available physical cores. Both capture commands must succeed before timing.

```sh
LINUX=ports/ffmpeg/results/recode/av/00f9b02/linux
REV=00f9b0215ad8bffc90def27bb54fe9c3012fb82f
python3 "$LINUX/admit.py" --stock "$STOCK" --candidate "$VIVE" --revision "$REV" \
  --admission "$RELEASE" --fixtures "$SCRATCH/av" --reference "$SCRATCH/stock.json" \
  --output "$SCRATCH/corrected-public"
python3 "$LINUX/admit.py" --stock "$STOCK" --candidate "$HOOKS" --revision "$REV" \
  --admission "$RELEASE" --fixtures "$SCRATCH/av" --reference "$SCRATCH/stock.json" \
  --trace --output "$SCRATCH/corrected-diagnostic"
python3 "$LINUX/../../b9d23b1/linux/run.py" --stock "$STOCK" --vive "$VIVE" --revision "$REV" \
  --fixtures "$SCRATCH/av" --admission "$SCRATCH/corrected-diagnostic/gate.json" \
  --cpus "$CPUS" --output "$SCRATCH/corrected-timing"
```
