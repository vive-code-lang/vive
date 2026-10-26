# FLAC encoder residual planning

The checked default PCM16 encoder now skips exact residual scans when a bound already determines the outcome. On the four measured inputs this cut median registered AVCodec wall time by 7–12% relative to the original checked encoder. All three checked variants produced identical compressed bytes.

| Channels | Samples/frame | Left only / original wall | Selected / original wall | Selected / stock wall (IQR) | Selected / stock CPU cycles | Selected / stock payload |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 256 | 0.927× | 0.932× | 0.825× (0.802–0.852) | 0.840× | 0.980× |
| 2 | 256 | 0.971× | 0.892× | 0.941× (0.935–0.966) | 0.948× | 0.940× |
| 1 | 4,096 | 0.926× | 0.929× | 0.980× (0.970–0.986) | 0.973× | 0.985× |
| 2 | 4,096 | 0.970× | 0.883× | 1.043× (1.000–1.054) | 1.037× | 0.967× |

The 4,096-sample stereo case still took 4.3% longer than stock. Compression also depends on the signal. For a separate 32,768-sample mono ramp, stock used 32,244 payload bytes and both checked planners used 36,174, a 12.2% increase. That comparison measured size only. [Registered corpus and original timing](upstream.json)

## Why some scans can be skipped

For `n` folded Rice residuals and divisor `d = 2^k`, summing their individual quotients can use up to `n−1` fewer bits than taking the quotient of their sum. The encoder already has the sum of folded residuals when it chooses the fixed predictor and Rice parameter. It can therefore bound the exact size of that chosen subframe without rereading PCM. Constant, verbatim and Rice with `k=0` have exact sizes immediately. The accompanying Lean proof establishes the interval for arbitrary nonempty residual lists and includes the header, warm-up and remainder costs. At the widest supported signed 17-bit input, fixed order four has coefficient magnitude sum 16, so the sum of folded residuals also fits comfortably in a machine word. [Lean proof](../../flac_encode_bound.lean) · [Subframe planner](../../flac_encode_subframe.vive)

The left-only control uses the upper bound for the left or mono channel when sizing a roomy packet. The selected planner also compares the intervals for independent right versus left-minus-right. It reads additional residuals only when the intervals leave the choice unresolved, retaining the independent channel on ties. If the predicted size exceeds the destination, it computes the exact size before the first write. A buffer with exactly enough space succeeds, one byte less refuses with both returned counts and all destination bytes untouched. The footer position comes from the actual encoded bit cursor. [Frame encoder](../../flac_encode.vive)

## Measurement and replay

Each of 16 rounds shuffled the four channel/block combinations, then the four encoders for each combination. Each observation warmed a persistent single-threaded AVCodec encoder with eight frames. The interval covered `avcodec_send_frame` and `avcodec_receive_packet` for 131,072 samples per channel, including packet allocation and release. PCM generation, process startup and final STREAMINFO flushing were outside the interval. Wall time used `CLOCK_MONOTONIC`, and process CPU cycles used macOS `proc_pid_rusage` on an Apple M5 Max. The public comparison runner records each variant's position, wall time, cycles, packet counts through the known corpus size, total payload bytes and a cumulative CRC16 footer sum. [Raw measurements and paired quartiles](planner.json) · [AVCodec client](../../upstream/flac_encode_api.c)

The original checked source is `c9dd996663799e97a09eec5ce938ba0c182aa668`. The left-only control applies the [ablation patch](left-bound.patch) to that revision. The selected source is the frame and subframe encoder in the same revision as this report. All variants used the same generic bit writer. Rebuilding each from those paths reproduced the corresponding measured encoder object byte-for-byte, and the selected object matched the separate registered FFmpeg acceptance build. The four portable clients' instruction sections matched their measured counterparts. The raw samples belong to this four-way campaign. [Earlier stock/original campaign](upstream.json) · [Selected registered encoder qualification](upstream-selected.json)

From the repository root with Core's `nativeC`, the pinned FFmpeg archive and a FLAC-capable Python SoundFile installed:

```sh
python3 ports/ffmpeg/upstream/flac_encode_build.py
python3 ports/ffmpeg/upstream/flac_encode_compare.py --check-only
python3 ports/ffmpeg/upstream/flac_encode_compare.py --report /tmp/flac-encode-planner.json
(cd core && lake env lean ../ports/ffmpeg/flac_encode_bound.lean)
```

The check-only run rebuilds the three checked variants from their source, verifies all four timed streams against FFmpeg and libsndfile, and compares 4,677 capacities across 450 seeded PCM blocks, including 2,882 untouched refusals. Its 16 decoded streams include stock and all three checked variants. The independent registered FFmpeg run passed 13 FATE targets per build and 12 explicit stock fallback controls. Xiph libFLAC 1.5.0 decoded all 32 stock/selected file/pipe outputs to the original PCM. The direct checked encoder also repeated its source interpreter, sanitizer, buffer-alias and short-capacity tests. [Reproduction harness](../../upstream/flac_encode_compare.py) · [Direct packet checks](frames.json) · [File and pipe checks](flac_output.json)
