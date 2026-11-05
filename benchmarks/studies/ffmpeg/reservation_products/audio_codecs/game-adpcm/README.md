# Registered game ADPCM packet portfolios

Decode DAT4, MTF, MAGIX, HVQM4 and HVQM2 through their FFmpeg registrations. Real MUSX and FWSE demuxers supply the DAT4/MTF packet boundaries. The original FATE stereo recording generates the 64- and 1,024-sample MAGIX/HVQM4 packets using each codec's original encoder decision. The Nintendo SDK sample supplies all 114 HVQM2 audio packets and 104,738 decoded samples. Independent sample decoders supply the complete PCM witnesses.

```sh
python3 -I benchmarks/studies/ffmpeg/reservation_products/prepare.py build game-adpcm --cache /tmp/vive-ffmpeg --repo . --cc clang --jobs 8
./benchmarks/bench study ffmpeg-port-game-adpcm -- --cache /tmp/vive-ffmpeg
./benchmarks/bench study ffmpeg-port-game-adpcm -- --cache /tmp/vive-ffmpeg --job official-dat4-14-demuxed --artifacts /tmp/vive-game-adpcm-sample
```

The prepared default took 0.52 seconds on an Intel Xeon Platinum 8573C. The full qualification covered 28 jobs, 98 arm outputs and 686 observations. Supply the original media during preparation with `--input NAME=PATH`. This study accepts wave and demo. The manifest lists source pins, download URLs, expected output witnesses and the default job. [Study manifest](study.json).

Each timed client holds the packets and decoder context in memory. The receiver preserves the original packet and demuxed shapes, native safety correction, first checked port, optimized port, GPL decoder additions, shared index operation and final HVQM2 ownership. Seven rotated rounds per shape compared the exact decoded samples. The shared source improved on earlier checked code. It still took 6.7–7.0% longer than corrected native C on 14-channel DAT4 and 9.4–9.6% longer on mono 64-sample HVQM4. Original hand-written and compiler-flag experiments are recorded separately in the historical table.

The compact report identifies each measurement's units and reference arm. The compressed table retains every fresh observation. The historical table preserves the original receiver and available controls. [Fresh report](results/xeon-8573c.json) · [Fresh observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/reservation_products/audio_codecs/game-adpcm/results/samples.jsonl.gz) · [Historical measurements](results/historical.json) · [Notices](NOTICE).

The shared preparation guide lists the two upstream source archives and Linux tools. [Audio study setup](../README.md).

To compare Core before and after unification on the same registered program, prepare with `--arm issuers` and select an `-issuers` job. [Matched issuer commands](../ISSUER_COMPARISON.md).

Compiling the same historical DAT4 provider at Clang -O3 brought the 14-channel case within 3.5% of native. The post issuer was within 4.4% on that case. Mono 64-sample HVQM4 remained 7.9–8.4% slower across both SDKs and cohorts. [Matched comparison](results/issuer-pair.json) · [Individual observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/reservation_products/audio_codecs/game-adpcm/results/issuer-pair-samples.jsonl.gz).
