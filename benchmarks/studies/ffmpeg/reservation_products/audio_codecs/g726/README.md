# Registered G.726 codec on ITU-T Appendix II vectors

Read the original NRM.M mu-law input and RN32FM.I reset codewords from the published ITU-T Appendix II software disk. The fixture builder reconstructs signed PCM and both G.726 bit packings independently. One-packet and eight-packet jobs use the actual registered encoder and decoder. Each checks the full receive result, including held data where the original client retained it.

```sh
python3 -I benchmarks/studies/ffmpeg/reservation_products/prepare.py build g726 --cache /tmp/vive-ffmpeg --repo . --cc clang --jobs 8
./benchmarks/bench study ffmpeg-port-g726 -- --cache /tmp/vive-ffmpeg
./benchmarks/bench study ffmpeg-port-g726 -- --cache /tmp/vive-ffmpeg --job official-sequence-g726-decode-instructions --artifacts /tmp/vive-g726-sample
```

The prepared default took 0.41 seconds on an Intel Xeon Platinum 8573C. The full qualification covered 32 jobs, 64 arm outputs and 128 observations. Supply the original media during preparation with `--input NAME=PATH`. This study accepts vectors. The manifest lists source pins, download URLs, expected output witnesses and the default job. [Study manifest](study.json).

The measured checked arm is the original stock-compatible provider at af336e9c. Its eight-packet resident calls took roughly 1.55–1.82 times native C time. Later ITU conformance and tandem corrections have a different semantic target. Their functional histories remain separate from these timing observations.

The compact report identifies each measurement's units and reference arm. The compressed table retains every fresh observation. The historical table preserves the original receiver and available controls. [Fresh report](results/xeon-8573c.json) · [Fresh observations](results/samples.jsonl.gz) · [Historical measurements](results/historical.json) · [Notices](NOTICE).

The shared preparation guide lists the two upstream source archives and Linux tools. [Audio study setup](../README.md).

To compare Core before and after unification on the same registered program, prepare with `--arm issuers` and select an `-issuers` job. [Matched issuer commands](../ISSUER_COMPARISON.md).

Both unification issuers used identical marked instructions on eight-packet decode. The post issuer took 1.78–1.79 times native resident time on this stock-compatible historical source. [Matched comparison](results/issuer-pair.json) · [Individual observations](results/issuer-pair-samples.jsonl.gz).
