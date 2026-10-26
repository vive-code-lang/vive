# Filtered MPEG-4 recoding on Apple M5 Max

Vive took **3.8% more wall time** than stock FFmpeg on the 320×192 clip and **4.1% more** on the 640×360 clip. It used 2.6% and 1.2% less child CPU time, respectively. On the nine-picture clip the launch order affected the result, and the interval includes equal wall time.

| Input | Pictures | Stock wall (ms) | Vive wall (ms) | Paired Vive/stock wall, 95% CI | Stock child CPU (ms) | Vive child CPU (ms) | Paired Vive/stock CPU, 95% CI |
|---|---:|---:|---:|---|---:|---:|---|
| 48×32 | 9 | 13.902 | 15.365 | 1.024 [0.945, 1.135] | 4.404 | 3.791 | 0.886 [0.864, 0.913] |
| 320×192 | 96 | 53.245 | 56.221 | 1.038 [1.032, 1.068] | 70.868 | 68.914 | 0.974 [0.970, 0.978] |
| 640×360 | 72 | 126.465 | 131.343 | 1.041 [1.027, 1.054] | 187.249 | 185.009 | 0.988 [0.984, 0.994] |

Each process opened a compressed Matroska file, decoded MPEG-4 B pictures, flipped each YUV420P picture horizontally, encoded with native MPEG-4, and wrote a Matroska stream to stdout redirected to the null device. The Vive executable used Core `07ba3363`’s C-generated reverse-map loop within each row. Both programs requested one thread per codec. The timer included process launch, file I/O, filters, codecs, muxing, flushes and process exit. CPU time sums user and system time across the child’s threads. The independent decoder, raw replay and diagnostic program ran before the timers. [All 144 process observations](bench.tsv) · [Timing method, commands and interval estimates](bench.json)

## Media comparisons

| Input | Frame rate | Compressed input file (bytes) | Filtered MPEG-4 packet bytes | Decoded YUV bytes | Rows reversed (Y / U / V) |
|---|---:|---:|---:|---:|---:|
| 48×32 | 24 | 12,797 | 11,408 | 20,736 | 288 / 144 / 144 |
| 320×192 | 24000/1001 | 4,457,673 | 4,381,329 | 8,847,360 | 18,432 / 9,216 / 9,216 |
| 640×360 | 25 | 12,228,087 | 12,658,232 | 24,883,200 | 25,920 / 12,960 / 12,960 |

Before encoding, stock’s registered filter matched an independent reversal of each decoded luma and chroma row. All 89,280 rows changed. Re-encoding these pixels with stock reproduced the direct filtered command's 17,050,969 compressed packet bytes. The public Vive program matched both controls on all 177 pictures, codec extradata, stream attributes, packet payloads and flags, filled and unfilled packet timestamps, picture types and display times, and all 33,751,296 decoded output bytes. [Media and clock evidence](qualification.json)

The Vive diagnostic observed two worker roles and 177 ordered frame handoffs. Each frame shell kept its identity while the filter replaced its three planes. Encoder retries reused those replacement planes. All 177 encoder and pre-mux timestamp tuples matched stock. On the nine-picture case Vive received packet PTS 5 after submitting encoder EOF, while stock received it before EOF. The other two inputs delivered their final two packets during drain in both programs. [Native frame custody and refusal tests](functional.md)

## Sampling

The 12 untimed warmups and 144 observations ran between 17:02:08.819 and 17:02:19.170 UTC on October 26, 2026. macOS 26.7.1 chose CPU placement on an 18-logical-CPU M5 Max. Each input ran in 24 blocks, 12 with stock first and 12 with Vive first. The seed was 20261026, and the runner shuffled the input order in each block. Each arm's times in the first table are medians of its 24 processes. Ratios are medians of the 24 within-block Vive/stock ratios. The 95% percentile intervals use 10,000 resamples within the two launch orders.

| Input | Wall ratio IQR | Wall ratio with stock first | Wall ratio with Vive first | Vive wall below stock | CPU ratio IQR |
|---|---|---:|---:|---:|---|
| 48×32 | [0.908, 1.289] | 0.979 | 1.291 | 11/24 | [0.832, 0.932] |
| 320×192 | [1.029, 1.074] | 1.038 | 1.042 | 3/24 | [0.968, 0.978] |
| 640×360 | [1.019, 1.061] | 1.061 | 1.021 | 2/24 | [0.981, 0.995] |

Every observation was retained. Block 12 included the slowest medium run for both arms (72.368 ms stock, 70.952 ms Vive) and the slowest large stock run (167.203 ms). The median ratio of CPU time to wall time was 0.314/0.250 (stock/Vive) on the short file, 1.318/1.224 on the medium file and 1.483/1.410 on the large file. These results apply to the two complete filtered commands on this host. The unfiltered comparison ran in a separate window. [Unfiltered two-worker measurements](../../../parallel/c2be66d/README.md)

The untimed warmups completed in two passes. The shared runner seeded their order before it shuffled the measured blocks. The following orders reproduce the full timer row order with the same seed. Individual warmup durations were never sampled.

| Pass | First → last |
|---|---|
| 1 | large Vive, medium stock, medium Vive, large stock, short Vive, short stock |
| 2 | medium Vive, medium stock, short Vive, large Vive, short stock, large stock |

## Reproduce

The application and runtime were `9e5bd7eff6890479ecba83b62c3e1c100e28e1a7`. Core compiler `07ba3363cd5da14675a82a273c0977d19c17fa09` generated the checked procedures. The stock program was FFmpeg 8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Vive linked the paired hybrid FFmpeg build at `0316e1041591dc4266f245edd2f4c2fdbb62d839` with image2 close patch `ebfb94e4ede324d0a9fa570ef467f38efadcd393`. Stock was built with Apple Clang 21.0.0. [Paired library build](../../../../io/image2/macos-build.json) · [Application build instructions](../../../../../recode/README.md)

Build the application with `--parallel-recode`. Add `--recode-test-hooks` for the diagnostic build. From the repository root, these commands regenerate the compressed inputs and rerun the comparison into fresh output files.

```sh
MEDIA=.research-cache/ffmpeg/vive-media-img2dec-close-builtin
FIXTURES=.research-cache/ffmpeg/recode-bench/regenerated-fixtures
REV=9e5bd7eff6890479ecba83b62c3e1c100e28e1a7
BIN=.research-cache/ffmpeg/releases/$REV
python3 ports/ffmpeg/results/recode/bench.py --stock "$MEDIA/stock/ffmpeg" \
  --fixtures "$FIXTURES" --prepare
python3 ports/ffmpeg/results/recode/hflip/bench.py --stock "$MEDIA/stock/ffmpeg" \
  --vive "$BIN/public/vive-ffmpeg" --hooks "$BIN/diagnostic/vive-ffmpeg" \
  --fixtures "$FIXTURES" --revision "$REV" \
  --compiler-revision 07ba3363cd5da14675a82a273c0977d19c17fa09 \
  --library-revision 0316e1041591dc4266f245edd2f4c2fdbb62d839 \
  --library-patch-revision ebfb94e4ede324d0a9fa570ef467f38efadcd393 \
  --gate /tmp/hflip-qualification.json --measure /tmp/hflip-bench.json
```

Omit `--measure` to run the media and ownership checks alone. [Benchmark runner](../../bench.py)
