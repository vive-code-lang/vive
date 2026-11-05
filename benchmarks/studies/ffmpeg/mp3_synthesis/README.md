# MP3 synthesis in complete decoder commands

The fixed-point and floating-point studies measure two different changes to MP3 synthesis. Both run FFmpeg 8.1.1 and compare the entire decoded PCM stream against stock before timing. The fixed study also runs Vive’s standalone command.

| Study | Source change | Timed command |
| --- | --- | --- |
| `ffmpeg-command-mp3-synthesis` | `2331f9585` → first DCT pass from `f9963900a`. The fixed decoder reads mirrored subband samples directly, saving 32 scratch writes and 32 reads per synthesis slot. Both products use Core `75e05043a`. | A fresh forced `mp3` decode of each complete original file to S16LE and F32LE. The original study summed eight fresh commands per observation. The bounded study measures one. |
| `ffmpeg-command-mp3-window` | `b382044f74` → window from `63663d65f`. The x86 float DSP reuses window loads across four output samples and preserves the original eight-tap rounding order. | A single-threaded `mp3float` process traverses one complete stream eight times and writes F32LE. Stock, original and grouped windows retain the original loop count. |

The fixed study uses `compl.bit`, `he_44khz.bit`, `l3-test45.bit` and `l3-he_mode.bit`. The floating-point study uses the first three. The receiver checks the original byte count for each format and compares all PCM bytes before measuring the command with `/dev/null` as its destination. The fixed experiment’s archived direct DCT, ring-state, mutation, sanitizer and decoder-call counts describe separate qualifications. [Fixed DCT history](history.json) · [Float window history](window-history.json)

## Prepare the original products

Use Linux x86-64, Python 3.11 or newer, Lean 4.19.0, GCC, NASM, make and zlib development headers. The source inventories reconstruct the original media and compiler inputs from public Vive commits. FFmpeg’s upstream notices accompany the staged sources.

```sh
OUT=/tmp/vive-mp3-synthesis-study
mkdir -p "$OUT"
curl -fL https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/239f2c733de417201d7ad3b3b8b0d9b63285b2b1 -o "$OUT/ffmpeg.tar.gz"
python3 benchmarks/studies/ffmpeg/fetch_media.py mp3-synthesis --cache "$OUT/products"

python3 benchmarks/studies/ffmpeg/pcm_codecs/issuers/stage.py --repo . --output "$OUT/issuers" 75e05043a
(cd "$OUT/issuers/75e05043a/core" && lake build nativeC)
python3 benchmarks/studies/ffmpeg/mp3_synthesis/prepare.py stage --family fixed --sources "$OUT/sources"
python3 benchmarks/studies/ffmpeg/mp3_synthesis/prepare.py build --family fixed --sources "$OUT/sources" \
    --cache "$OUT/products" --archive "$OUT/ffmpeg.tar.gz" --core "$OUT/issuers/75e05043a/core"
```

The float study uses integer compiler `e7c2ebc45` and IEEE compiler `f48c20ca7`. The registered media source uses bounded bit reads. Its newer unary continuation requires a later instruction, so the replay stages the original bounded reader from `ceee3a840`. The reachable `bits_read` and `bits_read_bounded` procedures match the media revision. The only differing procedure is the unused `bits_unary_continue`. Both window products use the same reader. [Source revisions](window-sources/inventory.json)

```sh
python3 benchmarks/studies/ffmpeg/flac-resident/prepare.py --repo . --work "$OUT/float-tools" \
    --sources "$OUT/float-tools/sources" --study analysis --sources-only --archive "$OUT/ffmpeg.tar.gz"
for issuer in integer ieee; do
    (cd "$OUT/float-tools/sources/compiler-$issuer/core" && lake build nativeC)
done
python3 benchmarks/studies/ffmpeg/mp3_synthesis/prepare.py stage --family window --sources "$OUT/sources"
python3 benchmarks/studies/ffmpeg/mp3_synthesis/prepare.py build --family window --sources "$OUT/sources" \
    --cache "$OUT/products" --archive "$OUT/ffmpeg.tar.gz" \
    --core "$OUT/float-tools/sources/compiler-integer/core" --ieee-core "$OUT/float-tools/sources/compiler-ieee/core"
```

## Run or diagnose

```sh
./benchmarks/bench study ffmpeg-command-mp3-synthesis --cache "$OUT/products" --sources "$OUT/sources"
./benchmarks/bench study ffmpeg-command-mp3-window --cache "$OUT/products" --sources "$OUT/sources"
./benchmarks/bench study ffmpeg-command-mp3-synthesis --cache "$OUT/products" --sources "$OUT/sources" \
    --job he_44khz.bit-f32le --cpu 4 --warmups 2 --rounds 10 --artifacts "$OUT/he-run"
```

Choose an available physical CPU and keep its SMT sibling idle. The artifact directory records each child’s wall and CPU time, context switches and peak RSS, the first full-output invocation, and every complete qualified PCM stream. The registered build receipts identify the real undefined `vive_mp3_synth_fixed` and `vive_mp3_float_window` imports in their respective decoder objects. The native synthesis-window cases exercise the arithmetic separately with Clang++ and Rust controls.

## Linux qualification

All eight products built from the public source reconstruction on a Xeon Platinum 8573C with GCC 13.3.0. The two studies produced 11 distinct complete PCM outputs totaling 64,316,160 bytes. Every arm matched stock in both timing windows. With the products cached, the default fixed study took 2.85 seconds and the float window study took 5.21 seconds.

Across the eight fixed DCT jobs, the revised pass reduced median paired wall time by 0.6–2.8% for standalone and 2.6–5.4% for registered FFmpeg. It won 141 of 160 standalone pairs and 154 of 160 registered pairs. Grouping the float window reduced median paired wall time by 10.8–15.8% and won all 36 direct comparisons. The fixed study ran two ten-round windows, and the float window study ran two six-round windows. [Qualification and per-file medians](results/linux.json) · [All 908 primary process samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/mp3_synthesis/results/paired.tsv.gz)
