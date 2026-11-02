# Registered FFmpeg audio benchmarks

These studies drive FFmpeg through its public codec or format APIs and its command-line tool. The frozen Vive providers, upstream configuration and output witnesses are part of each study. The ordinary default selects a small original workload. Named jobs retain the complete recordings and the historical measurement boundaries.

Use Linux with Lean 4.19.0, Clang, GNU make, NASM, FFmpeg's configuration dependencies and Valgrind for instruction jobs. Download both upstream source distributions into the shared cache once. The release and Git trees are built independently.

```sh
export VIVE_FFMPEG_CACHE=/tmp/vive-ffmpeg
mkdir -p "$VIVE_FFMPEG_CACHE"
curl -fL https://ffmpeg.org/releases/ffmpeg-8.1.1.tar.xz \
  -o "$VIVE_FFMPEG_CACHE/ffmpeg-8.1.1.tar.xz"
curl -fL https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/239f2c733de417201d7ad3b3b8b0d9b63285b2b1 \
  -o "$VIVE_FFMPEG_CACHE/n8.1.1.tar.gz"
python3 -I benchmarks/studies/ffmpeg/reservation_products/prepare.py build g722 \
  --repo . --cc clang --jobs 8
./benchmarks/bench study ffmpeg-port-g722
```

Pass `--input NAME=PATH` during preparation to use an existing copy of the recorded media. Use `--job NAME` for a particular receiver, `--cpu N` to pin its work and `--artifacts DIR` to keep all raw observations. Clocks inside the resident C clients measure a smaller interval than an FFmpeg command. Callgrind jobs identify the marked region and compare the complete output before counting.

| Codec or format | What the receiver exercises |
| --- | --- |
| [FastAudio](fastaudio/README.md), [VIMA](vima/README.md) | Original film packets, stateful registered decoding and complete movie PCM |
| [aptX](aptx/README.md) | Standard and HD encode/decode, five historical checked providers and file/stdin transports |
| [DSD and DST](dsd/README.md) | Four DSD layouts, FIR variants, native DST packet ownership and complete DFF movies |
| [G.722](g722/README.md), [G.726](g726/README.md) | Registered predictor and codec operations on recorded speech and ITU inputs |
| [G.726 AVFormat](g726-format/README.md) | Header and packet ownership, AVIO failures, complete Axis recording |
| [N64 VADPCM](n64-vadpcm/README.md), [game ADPCM](game-adpcm/README.md) | Author waveforms, demuxed game packet shapes, predictor state and held output |
| [FLAC fixed-order](flac-fixed-order/README.md) | Four decoded textures, fixed-worker and entry instructions, compiler work, code size and weighted playback |
| [QOA](qoa-decoder/README.md), [MACE](mace-held/README.md) | Complete decoded packets and retained frames |

Five studies also compare the same registered provider across Core unification and against a matched Clang optimization-level control. [Issuer comparison and commands](ISSUER_COMPARISON.md).
