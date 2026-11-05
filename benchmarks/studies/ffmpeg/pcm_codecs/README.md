# Registered PCM codec commands

These studies run the original FFmpeg 8.1.1 NUT decode-and-reencode command. Its source is deterministic stereo S16LE at 44.1 kHz. FFmpeg’s stock encoder makes the input fixture for every codec. Before timing, each arm must produce the same complete NUT stream as stock at the original input and output byte counts. Each public AVCodec encoder and decoder must also match the original independent byte-conversion oracle on 513 stereo frames. The byte oracle covers both integer edge values and IEEE bit patterns.

| Study | Registered products | Default workload |
| --- | --- | --- |
| `ffmpeg-command-linear-pcm` | Stock, `75e05043a` on the first codec, `91294e762` on the same source and FFmpeg objects, and `d60d09cc5` on the optimized `4b80a760` codec | All five original 64 KiB jobs and the original 16 MiB U8 and planar S16BE jobs |
| `ffmpeg-command-pcm-xor` | Stock and the same 25-codec `2d42ca9da` module issued by `d60d09cc5` and `67502b058` | All 25 original 64 KiB jobs and the 16 MiB U16BE, S24LE, U24BE, S32BE and F32BE jobs |

The short inputs contain 16,384 stereo frames. The long inputs contain 4,194,304. A job named `CODEC-16m` selects the original long input for any codec in the study. The separate compiler-export and native map benchmarks isolate the emitted map bodies. These command clocks include process launch, FFmpeg format handling, the registered decoder and encoder, and the NUT muxer.

## Prepare once

Use Python 3.11 or newer, Git, Lean 4.19.0, GCC, make, NASM and the usual FFmpeg build tools. Start with an ordinary Vive checkout containing the public `fc01098a76a8` commit. The source inventory restores the original port files, runtime headers and license notices. The issuer instructions also describe staging from GitHub’s public source archive. [Compiler preparation](issuers/README.md)

```sh
OUT=/tmp/vive-pcm-codec-study
mkdir -p "$OUT"
curl -fL https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/239f2c733de417201d7ad3b3b8b0d9b63285b2b1 -o "$OUT/n8.1.1.tar.gz"
python3 benchmarks/studies/ffmpeg/pcm_codecs/issuers/stage.py --repo . --output "$OUT/issuers"
for pin in 75e05043a 91294e762 d60d09cc5 67502b058; do
    (cd "$OUT/issuers/$pin/core" && lake build nativeC)
done
python3 benchmarks/studies/ffmpeg/pcm_codecs/prepare.py stage --sources "$OUT/sources"
python3 benchmarks/studies/ffmpeg/pcm_codecs/prepare.py build --sources "$OUT/sources" \
    --issuers "$OUT/issuers" --archive "$OUT/n8.1.1.tar.gz" --cache "$OUT/products" \
    --cc gcc --jobs 4 --parallel 2
```

The lowering-only arm relinks the original checked FFmpeg objects with a newly issued static library. The other products use their historical configure scripts. Each product writes a build receipt naming its port, issuer, runtime and upstream FFmpeg revision.

## Run or diagnose

```sh
./benchmarks/bench study ffmpeg-command-linear-pcm --cache "$OUT/products" --sources "$OUT/sources"
./benchmarks/bench study ffmpeg-command-pcm-xor --cache "$OUT/products" --sources "$OUT/sources"
./benchmarks/bench study ffmpeg-command-pcm-xor --cache "$OUT/products" --sources "$OUT/sources" \
    --job pcm_s32be-16m --warmups 4 --rounds 12 --cpu 4 --artifacts "$OUT/s32be-run"
```

Choose an available physical core and keep its SMT sibling idle for paired timing. The receiver rotates the order for three or more arms. The artifact directory keeps the generated NUT input, complete qualified NUT streams, public API byte witnesses, first qualification command timings and every measured process. The first qualification writes a complete stream. The paired clocks write to `/dev/null`, as the original study did.

The archived `history.json` retains the original byte counts and paired stock-relative medians for all 60 short and long jobs. The first study used 32 pairs and four warmups. The later two 25-codec experiments each used 24 pairs and four warmups. The fresh three-way clock puts both later issuers in the same timing window. For the full original experiment, run the restored `ports/ffmpeg/pcm/codec/bench.py` with the original two sizes and the corresponding stock/checked products. [Historical measurements](history.json)

## Linux qualification

The Xeon Platinum 8573C replay used GCC 13.3.0, CPU 68 and two timing windows, each with four warmups and twelve paired rounds. All 37 jobs matched the complete stock NUT bytes. All 30 codecs passed both independent public AVCodec directions on every participating arm. The two default commands took 1.68 s and 3.51 s after preparation. The build log intervals and per-arm executable sizes are recorded separately from process timing. [Qualification and medians](results/linux.json) · [All 2,832 paired process samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/pcm_codecs/results/paired.tsv.gz)

The signed/unsigned XOR lowering reduced the U16BE 16 MiB command from 1.97–1.98× stock wall time to 1.037–1.039×. S32BE and F32BE moved from roughly stock to 1.177–1.182×. The fixed 32-bit and IEEE float paths both use the same zero-bias byte-swap map. An isolated rebuild restored the preceding wordwise implementation only when that map’s bias is zero. In two independent eight-round windows the S32BE and F32BE commands returned to 1.002–1.006× stock, while U32BE retained its 0.886–0.887× stock result. These measurements refer to the recorded historical issuers. [Counterfactual source](diagnose.py)

```sh
python3 benchmarks/studies/ffmpeg/pcm_codecs/diagnose.py --cache "$OUT/products" \
    --sources "$OUT/sources" --issuers "$OUT/issuers" --cpu 4 --artifacts "$OUT/zero-bias"
```
