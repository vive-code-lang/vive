# Resident FLAC encoding and LPC analysis

This study submits eight deterministic packed PCM16 texture frames to FFmpeg 8.1.1 at 44.1 kHz. It runs mono and stereo at 256 and 4,096 samples per frame. Each encoder stays open for a warm pass and every measured pass.

The **registered** timer covers `avcodec_send_frame`, `avcodec_receive_packet`, packet accounting and release. The **LPC** timer reads the actual deinterleaved, decorrelated and wasted-bit-reduced sample planes captured immediately before stock `ff_lpc_calc_coefs`. It measures coefficient analysis, selection and accumulation after warming the same planes. Opening the codec, building inputs, capturing planes, flushing, writing files and decoding the independent reference happen outside the timers.

## Run

On Linux x86-64, use system Clang, NASM, Make and Lean/Lake 4.19.0. Run these commands from the Vive checkout.

```sh
archive=/tmp/ffmpeg-n8.1.1.tar.gz
curl -L https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/239f2c733de417201d7ad3b3b8b0d9b63285b2b1 -o "$archive"
python3 benchmarks/studies/ffmpeg/flac-resident/prepare.py --archive "$archive" --cc clang
./benchmarks/bench study flac-resident-encoder
```

Preparation uses public Vive Git revisions and the source patches in this directory. A shallow checkout needs the public bases and compiler revisions listed in the inventory. Pass `--work /tmp/flac-study` to keep products outside the checkout, then set `VIVE_FFMPEG_FLAC_RESIDENT_PRODUCTS=/tmp/flac-study/products` for the runner. `--tools` accepts a prepared directory with `integer`, `ieee`, `before` and `after` Core trees. Each contains `core/.lake/build/bin/nativeC` and its matching `core/runtime`. [Source inventory](sources/inventory.json)

The default replays both historical comparisons and the pre/post-unification comparison. It runs all six arm orders once for each input and timer. Each measured pass count is the original count divided by 64 and rounded up. On the Xeon 8573C, building six products from empty source and product caches took **35.45 seconds** with the source archive and four compiler binaries prepared. Three cached default runs took **3.41–3.44 seconds**.

This command isolates one interval and retains the native trials, full outputs and captured inputs.

```sh
./benchmarks/bench study flac-resident-encoder -- \
  --study paired --scope lpc --shape 2x4096 --original-counts \
  --artifacts /tmp/flac-planes --report /tmp/flac-lpc.json --groups /tmp/flac-lpc.jsonl
```

That command uses the historical 770 measured passes after one warm pass. It ran in 5.36 seconds. Use `--rounds 12` for the original number of matched triples or `--passes N` for a short fixed-count experiment. The `registered`, `lpc` and separate `observed` binaries under each prepared product can also run directly on the retained PCM or captured-plane files.

## Comparisons

| Study | Three providers in each matched block |
|---|---|
| `analysis` | Stock FFmpeg, the checked order-selection encoder at `dbd7e7a480`, and the first checked LPC implementation at `24ad939377` |
| `paired` | Stock FFmpeg, `24ad939377`, and the paired-lag autocorrelation and AVX2 Welch implementation at `e81f0ca438` |
| `unification` | Stock FFmpeg and the frozen `e81f0ca438` provider compiled by `b5df8260c` and `c6014b6e7` |

The historical integer and typed-IEEE compilers are `e7c2ebc45` and `f48c20ca74`. The three provider revisions use the same 13 integer exports and the same 38 reachable procedure bodies. A later edit introduced `clz` in the unused `bits_unary_continue` procedure. The replay uses the original order provider’s admitted imports. All 13 compiled integer objects matched byte-for-byte across the three historical checked products. The unification pair uses one normalized procedure graph. An import wrapper selects typed storage for the earlier frontend. Both issuers link to the same FFmpeg registration objects.

Before timing, each checked product must match the complete stock warm-plus-measured FLAC stream and every selected order, shift and coefficient. Stock FFmpeg independently decodes the stream back to two exact copies of the eight-frame corpus. A separate instrumented client counts order selection, scalar or AVX2 window calls, and autocorrelation. On the measured host, the paired implementation entered the AVX2 window 16 times for mono and 32 times for stereo across warm and measured passes.

The fresh results below give the range of paired median elapsed-time ratios over four inputs and two seeds. Each seed ran 12 matched triples per study, input and timer.

| Candidate / control | Registered encoding | Captured LPC analysis |
|---|---:|---:|
| Order-selection encoder / stock | 2.642–2.748× | 0.922–1.012× |
| Paired-lag and AVX2 implementation / first checked LPC | 0.850–0.913× | 0.428–0.474× |
| Post-unification / pre-unification | 0.988–1.017× | 0.984–1.016× |

The order-selection encoder already spent 2.64–2.75× stock time producing packets while its LPC analyzer ran close to stock. This gives a separate measurement target for PCM preparation, fixed/Rice planning and bitstream writing. The independent C++ and Rust microcases exercise Welch windowing and autocorrelation at their individual operation boundaries. [Fresh measurements](results/xeon-8573c.json) · [Raw matched groups](results/xeon-8573c-groups.jsonl.gz) · [Historical audio reports](../audio/reports.json) · [Coverage and native cases](../../../coverage/ffmpeg-flac-resident.json)

## Source and licensing

The PCM generator uses the original seeded integer texture from the registered FLAC client. No third-party media is needed. The source patches retain the FFmpeg registration context and the notices from the historical Vive files. The adapted LPC and coding decisions retain their LGPL-2.1-or-later notices for Justin Ruggles, Lynne and Loren Merritt. The opt-in FFmpeg build enables version 3. The benchmark’s original client and observation code use the Vive project license. Include the project and applicable FFmpeg notices with a distributed product. [Vive license](../../../../LICENSE) · [Project notices](../../../../NOTICE) · [FFmpeg LGPL 2.1](../../../../ports/ffmpeg/upstream/licenses/COPYING.LGPLv2.1) · [FFmpeg LGPL 3](../../../../ports/ffmpeg/upstream/licenses/COPYING.LGPLv3)
