# Time a FLAC planner inside the FFmpeg encoder

This study asks how changing the frame planner affects the cost of encoding through FFmpeg 8.1.1's public API. Four native clients use the stock encoder, the original checked planner, that planner with a bound on the left channel, and the selected planner with stereo intervals. All three checked planners use the same patched FFmpeg SDK and entry point. The stock client uses the upstream SDK. [Client source](https://github.com/vive-code-lang/vive/blob/af16365297bd40a10cc24cfee380168a0bf027d6/ports/ffmpeg/upstream/flac_encode_api.c) · [FFmpeg study guide](../README.md)

## Build and check the four clients

Start at the repository root with Vive revisions `c9dd99666` and `af1636529` in Git history. The first supplies the original planner. The second supplies the stereo planner, left-channel patch and Core compiler. Install Lean 4.19, a C compiler, make and FFmpeg's configure prerequisites. The builder downloads the pinned FFmpeg archive. For an offline build, supply `--archive /path/to/n8.1.1.tar.gz`. [Product builder](products.py) · [Original planner](https://github.com/vive-code-lang/vive/blob/c9dd996663799e97a09eec5ce938ba0c182aa668/ports/ffmpeg/flac_encode.vive) · [Left-channel patch](https://github.com/vive-code-lang/vive/blob/af16365297bd40a10cc24cfee380168a0bf027d6/ports/ffmpeg/results/flac-encode/left-bound.patch) · [Stereo planner](https://github.com/vive-code-lang/vive/blob/af16365297bd40a10cc24cfee380168a0bf027d6/ports/ffmpeg/flac_encode.vive)

```sh
work=$(mktemp -d)
python3 benchmarks/studies/ffmpeg/flac_planner/products.py --cache "$work"
./benchmarks/bench study ffmpeg-flac-planner-avcodec -- \
  --cache "$work" --check-only --artifacts "$work/check"
```

The check needs a Python environment with SoundFile and libsndfile. Pass `--oracle-python /path/to/python` to select it. For each of the four inputs, stock FFmpeg and libsndfile must decode all four streams to the original PCM. The three checked streams must agree byte for byte. The driver also compares the original and selected exporters on 4,677 output capacities. Both must leave the output untouched in the 2,882 refusal cases. [Qualification driver](qualify.py)

## Measure warmed encoding

Reuse the build in the same shell. The default records two blocks per input, or 32 warmed intervals. To repeat the original schedule, add `--scope original --seed 20261026` for 16 blocks per input and 256 intervals. Use `--cpu N` for a fixed Linux CPU. Each schedule runs the complete qualification before timing.

```sh
./benchmarks/bench study ffmpeg-flac-planner-avcodec -- \
  --cache "$work" --artifacts "$work/clock"
```

Each input contains eight generated PCM16 frames at 44,100 Hz, in mono or stereo with 256 or 4,096 samples per frame. The client opens the encoder, prepares the frames and warms it once. Each measured interval submits 131,072 samples per channel. It covers timestamp assignment, `avcodec_send_frame`, `avcodec_receive_packet`, counting packet bytes and CRC footers, and releasing packets. Draining the encoder, decoding the stream and checking capacity are outside that interval.

Read `$work/clock/report.json` for the product sources, qualification and paired observations under `measured`. Wall time is in nanoseconds. macOS also records process CPU cycles, and Linux records sibling activity when a CPU is selected. [Measurement driver](observe.py) · [Recorded M5 and Xeon results](MEASUREMENTS.md)

## Recompute the original report

With the same Vive Git history and a C compiler, use `--recorded` to check the paired statistics of the 256 saved M5 intervals. This runs independently of the native client build.

```sh
./benchmarks/bench study ffmpeg-flac-planner-avcodec -- \
  --recorded --cache /tmp/flac-records --artifacts /tmp/flac-original
```

The report identifies its source as `original recorded M5 intervals`. Read the saved comparisons in `original.summaries`. To replay the original Mac binaries themselves, pass `--original-m5-cache /path/to/ffmpeg-cache` to the product builder. It expects the four clients under `flac-encode-perf/release/portable`. [Original observations](https://github.com/vive-code-lang/vive/blob/af16365297bd40a10cc24cfee380168a0bf027d6/ports/ffmpeg/results/flac-encode/planner.json)
