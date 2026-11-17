# Linear prediction in libavcodec

FLAC, ALAC, MLP, TrueHD and RealAudio 14.4 share the same coefficient fit. The caller selects prediction order, coefficient precision, quantization shifts and Levinson or weighted Cholesky analysis. The original `ff_lpc_calc_coefs` entry and direct Surface callers both use [the shared implementation](analysis.vive). The registered comfort-noise and AAC encoders use the integer and floating [reflection coefficient routines](reflection.vive).

The coefficient matrix has 32 signed words per row. Row `order - 1` contains the coefficients for that order. Surface callers can reuse one workspace of `18448 + 8 * samples` bytes. The libavcodec adapter borrows the window and least-squares storage already owned by its LPC context. The floating Hann window calls the same platform cosine as upstream.

FFmpeg's CPU selection and compiler floating-point choices affect the encoded bytes. The configure probe measures scalar contraction and ordered reductions with the target C flags. Cross builds without a target runner measure them when the context opens. A caller's effective CPU mask selects the reduction used for that context. The RISC-V implementation uses the target instructions for vector-length selection and unordered summation.

## Compare against FFmpeg 8.1.1

With Core's `nativeC` built, run these commands from the repository root. Set `FFMPEG_ARCHIVE` to the pinned FFmpeg source archive.

```sh
python3 ports/ffmpeg/lpc/build.py stock --archive "$FFMPEG_ARCHIVE" --out /tmp/vive-lpc
python3 ports/ffmpeg/lpc/build.py vive --archive "$FFMPEG_ARCHIVE" --out /tmp/vive-lpc
python3 ports/ffmpeg/lpc/registered_check.py --stock /tmp/vive-lpc/stock/ffmpeg --candidate /tmp/vive-lpc/vive/ffmpeg
make -C /tmp/vive-lpc/vive fate-checkasm-lpc
python3 ports/ffmpeg/lpc/dsp_check.py --stock /tmp/vive-lpc/stock --candidate /tmp/vive-lpc/vive
python3 ports/ffmpeg/lpc/lpc_check.py --stock /tmp/vive-lpc/stock --out /tmp/vive-lpc/coefficients --roundings nearest down up zero
```

The private DSP callbacks retain the CPU selection made at context initialization. Their differential includes aligned and unaligned caller buffers, nonzero prefix and suffix samples, and the floating environment for both the Welch window and autocorrelation.

The command comparison checks packet timing, boundaries and encoded payloads. The coefficient comparison drives the original configured library and records the selected order, every output word, untouched rows and floating exception flags. The [weighted-fit oracle](lpc_cholesky_check.py) can isolate a difference before quantization.
