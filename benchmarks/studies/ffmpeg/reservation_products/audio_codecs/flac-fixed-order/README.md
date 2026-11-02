# Registered FLAC fixed-order decoder

Generate the four original packet tapes and STREAMINFO blocks from the upstream 200828-005 WAV. The receiver checks the complete decoded PCM and per-playback digest for each texture. The strict public registration and private channel-plane registration use their own historical compiler and fixed-order provider sources. The controls vary the literal order, extent, caller, copy and optimization level independently.

```sh
python3 -I benchmarks/studies/ffmpeg/reservation_products/prepare.py build flac-fixed-order --cache /tmp/vive-ffmpeg --repo . --cc clang --jobs 8
./benchmarks/bench study ffmpeg-port-flac-fixed-order -- --cache /tmp/vive-ffmpeg
./benchmarks/bench study ffmpeg-port-flac-fixed-order -- --cache /tmp/vive-ffmpeg --job official-private-l0-instructions --artifacts /tmp/vive-flac-fixed-order-sample
```

The prepared default took 1.81 seconds on an Intel Xeon Platinum 8573C. The full qualification covered 40 jobs, 189 arm outputs and 378 observations. Supply the original media during preparation with `--input NAME=PATH`. This study accepts wav. The manifest lists source pins, download URLs, expected output witnesses and the default job. [Study manifest](study.json).

On 282 fixed-subframe calls, the selected O3 worker consumed 792,564 guest instructions against 871,896 before specialization. Its object shrank from 19,904 to 19,872 bytes. The actual ELF .text section shrank from 11,347 to 11,331 bytes. GNU size's aggregate text column shrank from 16,939 to 16,907 bytes. The native helper accounted for 339,276 instructions. The whole checked entry, the worker, nativeC export, static footprint and resident AVCodec clocks have separate jobs. The original private weighted elapsed result was 1–2% slower despite fewer worker instructions. The reconstructed private receiver reproduces all 16 original marked entry counts. The strict O3 receiver reproduces the worker counts and whole-entry delta, with 9,704 additional whole-entry instructions in both baseline and candidate.

The compact report identifies each measurement's units and reference arm. The compressed table retains every fresh observation. The historical table preserves the original receiver and available controls. [Fresh report](results/xeon-8573c.json) · [Fresh observations](results/samples.jsonl.gz) · [Historical measurements](results/historical.json) · [Notices](NOTICE).

The shared preparation guide lists the two upstream source archives and Linux tools. [Audio study setup](../README.md).
