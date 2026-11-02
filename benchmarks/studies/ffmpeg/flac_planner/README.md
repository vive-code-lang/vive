# Registered FLAC frame planner

This study clocks FFmpeg 8.1.1 encoding through the public `avcodec_send_frame` and `avcodec_receive_packet` API. Four separately linked clients run the stock encoder, the original checked planner, the original planner with its left-channel bound, and the selected stereo-interval planner. The original experiment recorded 16 balanced blocks for each of four inputs on an M5 Max. [Original operator](https://github.com/vive-code-lang/vive/blob/af16365297bd40a10cc24cfee380168a0bf027d6/ports/ffmpeg/upstream/flac_encode_compare.py) · [Registered client](https://github.com/vive-code-lang/vive/blob/af16365297bd40a10cc24cfee380168a0bf027d6/ports/ffmpeg/upstream/flac_encode_api.c) · [Original data](https://github.com/vive-code-lang/vive/blob/af16365297bd40a10cc24cfee380168a0bf027d6/ports/ffmpeg/results/flac-encode/planner.json)

Prepare from a Vive checkout containing the two recorded revisions. Building requires Lean 4.19, a C compiler, make, FFmpeg's configure prerequisites and the pinned upstream source. The qualification also uses Python SoundFile with libsndfile. The source builder downloads the pinned FFmpeg archive when `--archive` is omitted.

```sh
python3 benchmarks/studies/ffmpeg/flac_planner/products.py \
  --repo . --cache /tmp/flac-planner --archive /path/to/n8.1.1.tar.gz --jobs 8

./benchmarks/bench study ffmpeg-flac-planner-avcodec \
  --cache /tmp/flac-planner --artifacts /tmp/flac-planner-quick

./benchmarks/bench study ffmpeg-flac-planner-avcodec \
  --cache /tmp/flac-planner --scope original --seed 20261026 \
  --artifacts /tmp/flac-planner-full

./benchmarks/bench study ffmpeg-flac-planner-original-blocks \
  --cache /tmp/flac-planner --artifacts /tmp/flac-planner-recorded
```

Use `--oracle-python` for a Python environment containing SoundFile and `--cpu` to pin Linux runs. The quick schedule runs two balanced blocks per input, giving 32 warmed in-child intervals. The full schedule runs 16 per input, giving 256. The original-blocks selector rereads all 256 saved M5 intervals and checks the reported paired median and quartiles. It requires Git source history and a C compiler, and can run before the source-built clients are prepared.

The original checked source comes from `c9dd99666`. The left-only treatment applies the retained patch to that same source. The selected treatment and issuer come from `af1636529`. All three use the same patched FFmpeg SDK and the same external entry point. Stock uses the unmodified upstream SDK. The source builder also accepts `--original-m5-cache /path/to/ffmpeg-cache` for the four original Mac clients retained under `flac-encode-perf/release/portable`. [Original checked frame](https://github.com/vive-code-lang/vive/blob/c9dd996663799e97a09eec5ce938ba0c182aa668/ports/ffmpeg/flac_encode.vive) · [Left-bound patch](https://github.com/vive-code-lang/vive/blob/af16365297bd40a10cc24cfee380168a0bf027d6/ports/ffmpeg/results/flac-encode/left-bound.patch) · [Selected frame](https://github.com/vive-code-lang/vive/blob/af16365297bd40a10cc24cfee380168a0bf027d6/ports/ffmpeg/flac_encode.vive)

Each input has eight seeded 44,100 Hz PCM16 texture frames, in mono or stereo at 256 or 4,096 samples per frame. The client opens the encoder and prepares the frames before one warm pass. Each timed interval submits 131,072 samples per channel and includes PTS assignment, send/receive, packet byte and CRC-footer accounting, and packet release. Drain, stream decoding and capacity tests run outside that interval. Darwin records the process CPU-cycle delta from `proc_pid_rusage`. Linux reports wall nanoseconds and sibling activity.

Every fresh schedule first checks 16 complete FLAC streams against the source PCM with both stock FFmpeg and libsndfile. The three checked streams must match byte-for-byte for each input. The original and selected exporters separately pass 4,677 capacity comparisons, including 2,882 refusals with untouched output. The registered-client timings complement the stereo planner helper cases and the separate eight-texture LPC study. [Source and finite checks](https://github.com/vive-code-lang/vive/blob/af16365297bd40a10cc24cfee380168a0bf027d6/ports/ffmpeg/upstream/flac_encode_check.py) · [Fresh two-host results](MEASUREMENTS.md)
