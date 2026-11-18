# Configurable IIR filter

FFmpeg's `aiir` accepts digital or analog transfer functions, lattice-ladder coefficients, and several representations of poles and zeros. Surface reads the coefficients, maps them to the digital domain, selects the realization and carries its state across audio frames.

The algorithm comes from FFmpeg’s `libavfilter/af_aiir.c`, copyright 2018 Paul B Mahol, distributed under LGPL-2.1-or-later.

| Authored coefficients | Processing supported by FFmpeg |
| --- | --- |
| Digital or analog transfer function | Direct |
| Lattice-ladder | Direct lattice recurrence |
| Cartesian, polar or S-plane poles and zeros | Direct transfer function, serial biquads or parallel biquads |

The parallel form factors the poles and zeros into sections, measures their impulse responses and solves for the residues. The serial form uses the shared transposed direct-form II worker. All four realizations accept planar double, float, signed 32-bit and signed 16-bit PCM. Surface also evaluates the optional RGB0 response display, including unwrapped phase, group delay, text and line drawing. FFmpeg supplies its frames, thread dispatch, numeric scanner, font and timestamp conversions.

Two corrections are applied to the original C control and the selected filter. A one-column response now samples DC and has zero group delay. The final parallel integer stores saturate values outside the destination range and write zero for NaN, preserving the original per-section clipping counter. The upstream width-one renderer read beyond its delay array, and the out-of-range double-to-integer assignments had undefined C behavior. [Response width](response-width.patch) · [Integer conversion](parallel-quantization.patch)

Run the public commands and the coefficient check from the repository root.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.iir.build stock --archive /path/to/ffmpeg.tar.gz --out /tmp/aiir
python3 -m avfilter.iir.build vive --archive /path/to/ffmpeg.tar.gz --out /tmp/aiir
python3 -m avfilter.iir.check /tmp/aiir/stock/ffmpeg /tmp/aiir/vive/ffmpeg
python3 -m avfilter.iir.check_coordinates /tmp/aiir/src-stock /tmp/aiir/stock /tmp/aiir/link core/runtime /tmp/aiir/coordinates
python3 -m avfilter.iir.check_decompose /tmp/aiir/src-stock /tmp/aiir/stock /tmp/aiir/link/libvive_iir.a /tmp/aiir/decomposition
```

The public matrix checks PCM, clipping reports, held and writable frames, format refusals, and timestamped response images. Pass `--recording` to include a stereo WAV recording, or `--scalar` to disable FFmpeg's CPU feature flags.
