# 4XM predictive copy policies

The original registered decoder made 625,106 predictive block calls on three real films and none on the five isolated IFR2 packets. The original link wrapper observes width, height, constant/add/copy mode and source/destination stride relationship. The public build reproduced all four per-film counts from both original SDK origins and retained the full shape histogram. [Wrapper](histogram.c) · [Original counts](original-histograms.json) · [Fresh profiles and histograms](../results/fourxm-copy-instructions.json.gz)

| Input | Copy | Constant | Add | Total calls |
| --- | ---: | ---: | ---: | ---: |
| Version 1 | 126,156 | 2,545 | 19,772 | 148,473 |
| Version 2 | 91,022 | 6,307 | 11,702 | 109,031 |
| Dracula | 324,618 | 6,161 | 36,823 | 367,602 |
| Isolated IFR2 | 0 | 0 | 0 | 0 |

The pair, row and word variants at `28b99af76`, `f24ea2242` and `3683f3e2e` change one checked procedure under the same registered caller as `28dec4c22`. The word procedure is byte-identical to the later R42 `a0b38e05` source. The build links stock C, prior, pair and row providers, and both the `b5df8260c` and `c6014b6e7` issuers of the word provider to the same FFmpeg n8.1.1 SDK. The public stages use 59 inputs across four roles, including two distinct copy candidates and the row candidate’s retained strided-copy helper. [Source roles](study.json)

On the complete version-2 film the original prior and word actors executed 80,805,774 and 62,336,534 guest instructions. Both restored origins reproduced the 18,469,240-instruction difference. Each restored arm was 700 instructions above its saved version-2 value. The two public word issuers both executed 52,159,230, compared with 73,454,850 for the public prior provider. The two-seed CPU clock measured 1.120×/1.117× stock for selected words, 1.344×/1.342× for the prior provider, 1.351×/1.344× for pairs and 1.501×/1.499× for the row helper. Its 48 of 49 admitted groups accumulated 3.729 seconds inside the registered receiver across 288 children. [Guest profiles](../results/fourxm-copy-instructions.json.gz) · [Native clocks](../results/fourxm-copy-clock.json.gz)

The independent clean link used 1.139×/1.124× stock CPU for the selected word copy on version 2. Both six-arm seeds passed the idle-sibling condition. [Cold-link clocks](../results/fourxm-cold-clocks.json.gz)

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py stage fourxm-copy --cache "$CACHE"
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build fourxm-copy --cache "$CACHE" --archive "$FFMPEG_ARCHIVE" --cc clang-18 --tool before-core="$BEFORE_CORE" --tool after-core="$AFTER_CORE"
./benchmarks/bench study ffmpeg-port-fourxm-copy --cache "$CACHE" --input version2="$V2" --rounds 1
./benchmarks/bench study ffmpeg-fourxm-copy-instructions --cache "$CACHE" --input version2="$V2" --film version2 --cpu "$CPU" --artifacts "$OUT/guest"
./benchmarks/bench study ffmpeg-fourxm-predictor-distribution --cache "$CACHE" --input version2="$V2" --film version2 --cpu "$CPU" --artifacts "$OUT/shapes"
./benchmarks/bench study ffmpeg-fourxm-copy-clock --cache "$CACHE" --input version2="$V2" --film version2 --cpu "$CPU" --rounds 6 --seed 17 --seed 73 --artifacts "$OUT/cpu"
```

The original managed fields are `work/2026-10-28/bmp-codec-f89-ffmpeg-bmp-codec-f89/payloads/{fourxm-predictive-copy-3683f3e2,fourxm-predictive-copy-two-independent,r42-fourxm-a0b38e05-original,r42-fourxm-four-recovered-sdks}`. Pass the original `--actors` and `--copies` directories to the guest receiver for the two restored SDK cohorts. The PowerPC G4 records contain numeric, overlap, decoded-output and FATE conformance observations. The instruction and native timing tables use x86-64 products. [Registered decoder and media](../fourxm/README.md)
