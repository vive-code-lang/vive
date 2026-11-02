# MPEG audio Layer I and II

Measure the fixed and floating `mp1` and `mp2` decoders with the original parser client and complete FFmpeg file command. Each run captures and compares every PCM byte from stock and checked programs before running the original output-discarding command.

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build mpeg-layers \
  --archive /path/to/n8.1.1.tar.gz --cache /tmp/vive-ffmpeg --cc clang-18 --jobs 8
./benchmarks/bench study ffmpeg-port-mpeg-layers --cache /tmp/vive-ffmpeg
./benchmarks/bench study ffmpeg-port-mpeg-layers --cache /tmp/vive-ffmpeg \
  --job git-iso-layer1-mp1float-avcodec --rounds 8 --warmups 1
```

Cold preparation needs Lean 4.19.0, a Linux C toolchain, pkg-config, binutils and GNU Make. The R50 issuer shares the R48 compiler source and changes three Lean modules. The checked port retains its original ambient floating-point conversion for the caller’s rounding mode. Both upstream distributions support all jobs. Add `--arm git --arm official --tool official-archive=/path/to/ffmpeg-8.1.1.tar.xz` to prepare both. [Tagged source](https://github.com/FFmpeg/FFmpeg/archive/refs/tags/n8.1.1.tar.gz) · [Official release](https://ffmpeg.org/releases/ffmpeg-8.1.1.tar.xz)

The original ISO Layer I vector and XDCAM transport stream are fetched during cold preparation. To reuse them locally, pass `--input iso-layer1=/path/to/mp1-sample.mp1 --input xdcam=/path/to/xdcam8mp2-1s_small.ts`. Stock FFmpeg extracts the first XDCAM audio track without decoding and encodes the third input from the original seeded stereo PCM generator. [ISO vector](https://samples.ffmpeg.org/A-codecs/mp1-sample.mp1) · [XDCAM FATE input](https://fate-suite.ffmpeg.org/mpeg2/xdcam8mp2-1s_small.ts)

Job names combine the distribution (`git` or `official`), input (`iso-layer1`, `fate-layer2` or `encoder-layer2`), decoder (`mp1`, `mp1float`, `mp2` or `mp2float`) and caller (`avcodec` or `ffmpeg`). The direct client feeds 4,096-byte parser chunks and drains the codec. The command opens the elementary input through libavformat. Their parser and demuxer handle the ISO tail differently, so each caller uses its own stock PCM observation.

The quick parser uses 64 copies of the short ISO Layer I vector. The quick ISO FFmpeg command uses eight. Both Layer II callers use 16 copies. Four paired rounds at 8, 16, 32 and 64 copies were compared with the original full workload. The floating-point ISO parser measured 1.56× stock at 64 copies and 1.58× at 256. Its shorter two-copy trial measured 1.15×. The whole-file ISO caller measured 1.13× at eight copies and 1.12× at 256. [Calibration by caller and input](calibration.json)

Insert `full-` after the distribution, for example `git-full-iso-layer1-mp1float-avcodec`, to use the original 256 ISO, 256 XDCAM or 64 generated stream copies. [Original clocks](history.json) · [Fresh qualification](qualification.json)

The source stager preserves the project and upstream license notices. The two externally hosted media files are downloaded from their original sources during preparation.

To inspect the Layer I decoder in Callgrind, retain the normal job's inputs and commands, then count instructions inside its public libavcodec calls.

```sh
./benchmarks/bench study ffmpeg-port-mpeg-layers --job git-iso-layer1-mp1float-avcodec --artifacts /tmp/mp1-job
python3 benchmarks/studies/ffmpeg/reservation_products/audio/mpeg-layers/profile.py /tmp/mp1-job/report.json --out /tmp/mp1-instructions
```

The 64-copy floating-point job produced identical PCM. Its checked send callback executed 331,292,937 guest instructions against 177,603,721 in stock. The receive callbacks each executed 3,534,972. The checked sample reconstruction procedure accounted for 230,814,976 send instructions. [Registered callback profile](profile.json) · [Sample reconstruction issue #188](https://github.com/vive-code-lang/vive/issues/188)
