# Registered G.722 predictors, filter bank and trellis

Decode the original FATE conf-adminmenu packet stream with six- and eight-bit codewords. Compare the native implementation, checked predictors and complete checked filter-bank/decoder under native and scalar DSP dispatch. The encoder consumes the recorded G.191 input from openitu/STL at the pinned revision. It exercises 160 samples once and 320 samples four times, with trellis depths 0, 1, 3 and 5. Each role verifies every received byte.

```sh
python3 -I benchmarks/studies/ffmpeg/reservation_products/prepare.py build g722 --cache /tmp/vive-ffmpeg --repo . --cc clang --jobs 8
./benchmarks/bench study ffmpeg-port-g722 -- --cache /tmp/vive-ffmpeg
./benchmarks/bench study ffmpeg-port-g722 -- --cache /tmp/vive-ffmpeg --job official-encode-320-4-d1-dsp1 --artifacts /tmp/vive-g722-sample
```

The prepared default took 0.53 seconds on an Intel Xeon Platinum 8573C. The full qualification covered 64 jobs, 192 arm outputs and 384 observations. Supply the original media during preparation with `--input NAME=PATH`. This study accepts speech and wire. The manifest lists source pins, download URLs, expected output witnesses and the default job. [Study manifest](study.json).

Callgrind counts the registered send/receive interval. A separate preloaded AVCodec client returns operation wall and process CPU time, excluding command startup. The previous and complete trellis source roles retain the original checked bank comparison. At depths 1–5 the complete encoder took about 1.54–1.79 times native operation time. The two source distributions and both DSP dispatches agree on the depth-1 instruction excess. The older partial encoder's measured instructions remain in the historical table.

The compact report identifies each measurement's units and reference arm. The compressed table retains every fresh observation. The historical table preserves the original receiver and available controls. [Fresh report](results/xeon-8573c.json) · [Fresh observations](results/samples.jsonl.gz) · [Historical measurements](results/historical.json) · [Notices](NOTICE).

The shared preparation guide lists the two upstream source archives and Linux tools. [Audio study setup](../README.md).

To compare Core before and after unification on the same registered program, prepare with `--arm issuers` and select an `-issuers` job. [Matched issuer commands](../ISSUER_COMPARISON.md).

The original qualification also measured a three-allocation predecessor whose public source snapshot was unavailable. Replaying the recovered native, partial and complete executables reproduced every original wire byte and all 96 marked counts across the two FFmpeg distributions. With a restored original `cost` directory, run `python3 -I benchmarks/studies/ffmpeg/reservation_products/audio_codecs/g722/original_trellis.py COST --speech inpsp.bin --artifacts /tmp/g722-original`. Add `--all` for all 16 shapes. [Original product replay](results/archived-trellis-replay.json).

The two unification issuers had identical depth-1 instruction counts, 2.515 times native. Post-unification depth-1 resident time was 1.92–1.98 times native across both SDKs and cohorts. [Matched comparison](results/issuer-pair.json) · [Individual observations](results/issuer-pair-samples.jsonl.gz).
