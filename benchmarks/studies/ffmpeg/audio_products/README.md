# Registered PCM and WavPack products

These studies invoke the registered FFmpeg codecs, including their actual frame and packet callbacks. The PCM receivers check the complete encoded stream, decoded sample bytes and normalized diagnostics before timing. The WavPack receivers check every output byte against stock. The contextual encoder also decodes its output and compares it with the original stereo PCM.

| Study | Bounded input | Original geometry |
| --- | --- | --- |
| `ffmpeg-registered-disc-pcm` | DVD VOB and Blu-ray M2TS, stereo S16 and six-channel S24, encode and decode | 32 cells across both sizes, layouts and depths. Stock, the first owned implementation, its later byte-swap/channel-order change and a current-Core build run the same commands. |
| `ffmpeg-registered-s302m` | SMPTE 302M MPEG-TS, stereo S16 and six-channel S24 | 48 cells across 2/4/6/8 channels, 16/20/24 bits, both sizes and both directions. Stock and the original and current-Core checked callbacks use 1,024-sample input frames. |
| `ffmpeg-registered-daud` | Six-channel 96 kHz PCM, DAUD encode and decode | Four direction/size cells, with stock, the earlier checked loop and named bit reversal under the same original Core issuer. |
| `ffmpeg-wavpack-decode-corpus` | One decoded AVFrame from each of six original streams on both FFmpeg distributions | Complete stereo, mono, four-channel hybrid, float, false-stereo and zero-low-bit streams. `--all-ports` adds the intervening range, predictor-view and channel-view builds to stock, the first checked build and the final flag-reader build. |
| `ffmpeg-wavpack-contextual` | One 93,209-frame stereo FATE WAV, complete encode and decode | Eight passes through that WAV give 745,672 stereo frames. Both original application revisions run with stock and the two historical compilers on both FFmpeg source distributions. |
| `ffmpeg-wavpack-encoder-issuance` | Fresh export of `wv_encode_words`, followed by its original Clang compilation | Both original encoder sources and both compilers. C and object bytes, compiler CPU and wall time, and Clang CPU and wall time are reported separately. |
| `ffmpeg-wavpack-dsd` | Vendor-coded 64 KiB copy, fast and high DSD inputs, each through resident AVCodec and the FFmpeg command | The same three modes at 16 MiB and the original upstream DSD stream make 14 input/method cells. Stock, the checked frame envelope and the checked DSD implementation run each cell. |

PCM sizes denote stereo S16 input bytes. The receiver derives actual channel, sample and carrier extents. For example, the D-Cinema 64 KiB row reads 196,608 PCM bytes. Blu-ray emits fixed access units of 240 S16 frames or 360 S24 frames at 48 kHz. The decoder check verifies both the quantized input samples and every final zero-pad byte. The separate `ffmpeg-command-daud` study remuxes a DAUD carrier.

## Build and run

Use a public Vive Git checkout with the historical commit objects available. The preparation scripts stage original application sources under a temporary cache. The retained patches reconstruct the private review changes against public Git or an existing public reconstruction. The stages include the Vive license, notices and FFmpeg licensing texts. A built public Core, Lean 4.19.0 for the historical issuers, Clang 18, Git, GNU Make, Python 3.12 and the FFmpeg build dependencies are needed on Linux. The DSD study uses Linux child/process clocks and the original SMT-peer accounting.

Set `FFMPEG_GIT` to the n8.1.1 codeload archive at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`, `FFMPEG_RELEASE` to the official `ffmpeg-8.1.1.tar.xz`, and `WAVPACK_SOURCE` to `wavpack-5.9.0.tar.xz`. `PUBLIC_CORE` points to the built Core used for the current PCM control. The Linux receipt used `c6014b6e7`. [FFmpeg Git source](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1) · [FFmpeg release archive](https://ffmpeg.org/releases/ffmpeg-8.1.1.tar.xz) · [WavPack source](https://www.wavpack.com/downloads.html)

```sh
export VIVE_AUDIO_PRODUCTS="${TMPDIR:-/tmp}/vive-audio-products"
area=benchmarks/studies/ffmpeg/audio_products
python3 benchmarks/studies/ffmpeg/pcm_codecs/issuers/stage.py \
  --repo . --output "$VIVE_AUDIO_PRODUCTS/pcm-issuers" 67502b058
(cd "$VIVE_AUDIO_PRODUCTS/pcm-issuers/67502b058/core" && lake build nativeC)
python3 "$area/prepare.py" disc s302m daud --cache "$VIVE_AUDIO_PRODUCTS" \
  --archive "$FFMPEG_GIT" --core "$PUBLIC_CORE" \
  --daud-core "$VIVE_AUDIO_PRODUCTS/pcm-issuers/67502b058/core" -j 4

python3 "$area/prepare_wavpack.py" sources --cache "$VIVE_AUDIO_PRODUCTS"
python3 "$area/prepare_wavpack.py" issuers --cache "$VIVE_AUDIO_PRODUCTS"
python3 "$area/prepare_wavpack.py" media --cache "$VIVE_AUDIO_PRODUCTS"
python3 "$area/prepare_wavpack.py" build --cache "$VIVE_AUDIO_PRODUCTS" \
  --ffmpeg "git=$FFMPEG_GIT" --ffmpeg "official=$FFMPEG_RELEASE" -j 4
python3 "$area/prepare_dsd.py" --cache "$VIVE_AUDIO_PRODUCTS" \
  --archive "$FFMPEG_GIT" --vendor-archive "$WAVPACK_SOURCE" -j 4
```

For the PCM products, `--sources-only` reconstructs the original application and compiler sources. On the WavPack builder, `--role stock --role baseline --role flags` builds the default six-stream decoder controls. The encoder study additionally needs `8cd/2b90`, `8cd/807e`, `0e829/2b90` and `0e829/807e`. `media --fate DIR` uses an existing upstream FATE tree. The setup otherwise retrieves the original files from FFmpeg. The DSD generator decodes its source with `wvunpack`, re-encodes each prescribed coding mode, and checks every restored DSD byte. [FFmpeg audio reference files](https://fate-suite.ffmpeg.org/audio-reference/) · [FFmpeg WavPack inputs](https://fate-suite.ffmpeg.org/wavpack/)

```sh
./benchmarks/bench study ffmpeg-registered-disc-pcm -- --check-only
./benchmarks/bench study ffmpeg-registered-s302m -- --all-layouts --cpu 80
./benchmarks/bench study ffmpeg-registered-daud -- --original --cpu 80
./benchmarks/bench study ffmpeg-wavpack-decode-corpus -- --original --all-ports --cpu 80
./benchmarks/bench study ffmpeg-wavpack-contextual -- --original --cpu 80
./benchmarks/bench study ffmpeg-wavpack-encoder-issuance -- --cpu 80
./benchmarks/bench study ffmpeg-wavpack-dsd -- --original --cpu 80
```

`--check-only` executes the correctness comparisons and emits no timing samples. Each measured PCM or ordinary WavPack sample includes launching FFmpeg, codec work and process exit. PCM timing uses the original null destination. WavPack timing sends its original `pipe:1` output to a null sink. Explicit warmups have separate records. The Linux clocks report the child’s user and system CPU time and the parent’s elapsed wall time. The correctness pass warms the OS page cache before measurement. The DSD resident timer starts outside the process. It includes startup, packet preload and 32 complete send/receive/flush cycles on each small input, or one cycle on the larger inputs. Complete F32 outputs are validated outside those clocks.

Git records identical WavPack and Core compiler trees for the channel-view revision and the final flag checkpoint’s public parent. The original matched final and public-parent FFmpeg and FFprobe executables are byte-identical on both distributions. The separately archived channel and final executables differ, so their clock comparison includes build differences.

The full contextual encoder produces 2,498,751 WavPack bytes and 2,982,688 decoded S16 bytes. On Linux, each original application source emitted 42,690 C bytes and a 5,336-byte Clang object with 2b90. Under 807e, it emitted 43,801 C bytes and a 7,048-byte object. All four fresh objects matched their archived originals byte for byte.

Fresh Xeon qualification checked every original PCM layout across its registered roles. The bounded PCM clocks include 250 processes. The six-stream and contextual WavPack studies retained 576 timed processes across their bounded and original inputs. The DSD study retained 180 processes across its two clock boundaries and accepted every scheduled group under the original SMT-peer criterion. A fresh build from public inputs produced identical complete media on the selected WavPack controls. Its linked FFmpeg executables differed byte for byte from the archived applications.

The original reports and the fresh receipts have separate populations. The original encoder has two 192-process cohorts. The range, predictor-view and residual-channel decoder reports each contain 576 processes. The named reversal report clocks D-Cinema and separately qualifies S302M registration. The later owned S302M report supplies the 48 measured MPEG-TS cells. [Historical sources](history.json) · [Linux qualification](qualification-linux.json) · [Fresh raw samples](samples-linux.json.gz)
