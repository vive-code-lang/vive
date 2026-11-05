# Registered aptX and aptX HD

Encode and decode the complete stereo Luckynight recording with the FFmpeg 8.1.1 release and Git n8.1.1 SDKs. Each arm checks all 410 packets and the full PCM or coded output, including file and stdin transports. The standard stream occupies 418,952 bytes and decodes to 1,675,808 bytes. The HD stream occupies 628,428 bytes and decodes to 3,351,616 bytes.

```sh
python3 -I benchmarks/studies/ffmpeg/reservation_products/prepare.py build aptx --cache /tmp/vive-ffmpeg --repo . --cc clang --jobs 8
./benchmarks/bench study ffmpeg-port-aptx -- --cache /tmp/vive-ffmpeg
./benchmarks/bench study ffmpeg-port-aptx -- --cache /tmp/vive-ffmpeg --job official-aptx-hd-decode-file --artifacts /tmp/vive-aptx-sample
```

The prepared default took 1.49 seconds on an Intel Xeon Platinum 8573C. The full qualification covered 16 jobs, 96 arm outputs and 432 observations. Supply the original media during preparation with `--input NAME=PATH`. This study accepts wav. The manifest lists source pins, download URLs, expected output witnesses and the default job. [Study manifest](study.json).

The native arm contains the original upstream C correction. The five checked arms separate codeword policy, the first DSP, repaired DSP, full codec ownership and residual policy. Seven rotated file rounds and two stdin rounds preserve complete command wall and child CPU time. The optimized checked decoder was 8–10% slower than corrected native C on both source distributions. Codeword-only decode was within 1.2%. The first DSP was about 2.5 times slower; the final HD encoder was faster than native.

The compact report identifies each measurement's units and reference arm. The compressed table retains every fresh observation. The historical table preserves the original receiver and available controls. [Fresh report](results/xeon-8573c.json) · [Fresh observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/reservation_products/audio_codecs/aptx/results/samples.jsonl.gz) · [Historical measurements](results/historical.json) · [Notices](NOTICE).

The shared preparation guide lists the two upstream source archives and Linux tools. [Audio study setup](../README.md).

To compare Core before and after unification on the same registered program, prepare with `--arm issuers` and select an `-issuers` job. [Matched issuer commands](../ISSUER_COMPARISON.md).

In the two matched cohorts, both unification issuers took about 15% longer than corrected native C to decode. Recompiling the historical provider at Clang -O3 left its 8–9% gap. [Matched comparison](results/issuer-pair.json) · [Individual observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/reservation_products/audio_codecs/aptx/results/issuer-pair-samples.jsonl.gz).

At fixed historical compiler, source and Clang flags, removing the private inline hint increased paired aptX decode time by 11.3–11.8% across two CPU affinities and both SDKs. Every decoded PCM byte matched. Run `python3 -I benchmarks/studies/ffmpeg/reservation_products/audio_codecs/aptx/inline_probe.py --cache /tmp/vive-ffmpeg --artifacts /tmp/aptx-inlining` after preparing the issuer comparison. [Inlining result](results/inline-hint.json) · [Individual observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/reservation_products/audio_codecs/aptx/results/inline-hint-samples.jsonl.gz).
