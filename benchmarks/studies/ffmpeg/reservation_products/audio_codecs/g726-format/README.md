# Raw G.726 AVFormat packet custody

Open the original Axis G.726 recording through both FFmpeg demuxers. Run the original public AVFormat header and packet client for held-packet, short-input, failing AVIO and refused-stream histories. Compare the complete 202,800-byte recording over file and stdin. The native arm, checked packet implementation and shared numerical implementation run against independent release and Git SDKs.

```sh
python3 -I benchmarks/studies/ffmpeg/reservation_products/prepare.py build g726-format --cache /tmp/vive-ffmpeg --repo . --cc clang --jobs 8
./benchmarks/bench study ffmpeg-port-g726-format -- --cache /tmp/vive-ffmpeg
./benchmarks/bench study ffmpeg-port-g726-format -- --cache /tmp/vive-ffmpeg --job official-g726-held --artifacts /tmp/vive-g726-format-sample
```

The prepared default took 0.42 seconds on an Intel Xeon Platinum 8573C. The full qualification covered 24 jobs, 72 arm outputs and 144 observations. Supply the original media during preparation with `--input NAME=PATH`. This study accepts axis. The manifest lists source pins, download URLs, expected output witnesses and the default job. [Study manifest](study.json).

The original qualification records 4,524 process statuses per source distribution. Those observations establish behavior. The fresh receiver adds complete command wall and child CPU timings, including process setup and witness collection. The registered G.726 encoder/decoder has a separate study.

The compact report identifies each measurement's units and reference arm. The compressed table retains every fresh observation. The historical table preserves the original receiver and available controls. [Fresh report](results/xeon-8573c.json) · [Fresh observations](results/samples.jsonl.gz) · [Historical measurements](results/historical.json) · [Notices](NOTICE).

The shared preparation guide lists the two upstream source archives and Linux tools. [Audio study setup](../README.md).
