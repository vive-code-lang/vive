# RFC 3389 comfort noise

Configure FFmpeg with `--enable-libvive-cng` to build the registered `comfortnoise` encoder and decoder. The [encoder](encode.vive) estimates noise energy and ten reflection coefficients from signed PCM using the [shared LPC analysis](../lpc/reflection.vive). The [decoder](decode.vive) smooths each new spectral model, draws excitation from the [shared lagged Fibonacci generator](../avutil/lfg/lfg.vive) and produces 640 mono samples at 8 kHz. A flush clears model initialization and keeps the filter and random state. When an extreme filter produces a value outside the signed-32 range, the decoder uses the target’s native conversion before clipping to 16-bit PCM. That preserves the samples and floating-point exceptions observed through libavcodec.

The [synthesis filter](../celp/synthesis.vive) processes four samples together. FFmpeg's native compilers can carry opposite signs between successive multiply-adds. Directed floating-point rounding makes those choices observable in the PCM. Configure compiles the original filter into a temporary executable, compares it with the checked schedules and records the matching schedule in `ffbuild/celp_schedule.h`. A cross build can run the same comparison with FFmpeg's `--target-exec` option. Without a target runner it uses the default for the cross compiler. Compile the checked archive with the same floating-point and target flags as FFmpeg.

The paired client compares the public send/receive APIs under four rounding modes, including packet timing, frames, skip samples, flush, extreme models and exception flags.

```sh
python3 ports/ffmpeg/cng/check.py --stock /path/to/ffmpeg-stock-build --candidate /path/to/ffmpeg-checked-build
```
