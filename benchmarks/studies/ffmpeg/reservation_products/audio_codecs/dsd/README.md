# Registered DSD, streaming FIR and DST packet ownership

The four DSD decoders consume the same real stereo recording in interleaved and planar order, with least- or most-significant bit first. The historical four-packet client marks only the registered send/receive work. It compares every float output and verifies the retained packet and frame after closing the decoder. The first checked FIR, eight source-level experiments, the accepted streaming FIR and complete packet owner are available at their original crossings.

```sh
python3 -I benchmarks/studies/ffmpeg/reservation_products/prepare.py build dsd --cache /tmp/vive-ffmpeg --repo . --cc clang --jobs 8
./benchmarks/bench study ffmpeg-port-dsd -- --cache /tmp/vive-ffmpeg
./benchmarks/bench study ffmpeg-port-dsd -- --cache /tmp/vive-ffmpeg --job official-dst-buffer-fill --artifacts /tmp/vive-dsd-sample
```

The prepared default took 1.80 seconds on an Intel Xeon Platinum 8573C. The full qualification covered 22 jobs, 84 arm outputs and 168 observations. Supply the original media during preparation with `--input NAME=PATH`. This study accepts raw, dff, dst-compressed and dst-reference. The manifest lists source pins, download URLs, expected output witnesses and the default job. [Study manifest](study.json).

The initial FIR consumed about 2.12 times the native instructions. The accepted FIR used 4,873,840 instructions against 4,843,744 native on the interleaved case. DST has its own native decoder. Five jobs per upstream source reproduce its buffer-fill bug, malformed or skipped middle packet, compressed reference and complete 225-frame raw decode. The original fill changed 7,100 of 37,632 decoded bytes. The repair makes both fills identical and preserves the first 47,041 held bytes through close. The raw movie produces 8,467,200 PCM bytes. The compressed reference allows the original one-unit signed-16 conversion tolerance. Full-movie process time is a fresh observation; the historical direct-codec counter marks a smaller interval.

The compact report identifies each measurement's units and reference arm. The compressed table retains every fresh observation. The historical table preserves the original receiver and available controls. [Fresh report](results/xeon-8573c.json) · [Fresh observations](results/samples.jsonl.gz) · [Historical measurements](results/historical.json) · [Notices](NOTICE).

The shared preparation guide lists the two upstream source archives and Linux tools. [Audio study setup](../README.md).
