# AVTX transform codelets

FFmpeg's `av_tx_init` selects a transform for a length, direction, sample type, layout and set of CPU features. A codelet implements one part of that transform and may call a child through the function pointer stored in its context. This package supplies checked Surface implementations to the float, double and fixed-point registrations in `libavutil/tx_template.c`. The planner and its permutation maps have a separate guide. [Planner and maps](../tx_plan/README.md)

The FFT workers cover split-radix butterflies, factors 3, 5, 7, 9 and 15, prime-factor decomposition, and direct complex transforms. The direct transform caches coefficients for lengths through 1024 and computes them during larger transforms. RDFT, MDCT, DCT and DST workers reuse the selected children. DCT-II and DCT-III, for example, share coefficient generation and make a real FFT call between two rearrangements of the samples. Float operations use the host's floating-point environment. The fixed-point workers round and narrow at the points defined by FFmpeg. [Direct FFT](direct.vive) · [RDFT](rdft.vive) · [DCT-II and DCT-III](dct23.vive) · [DCT-I and DST-I](dcst1.vive)

## Compare the public products

Build the checked profile in both modes. Set `BUILD` to the output directory containing `stock/` and `vive/`. Each build contains `ffprobe` and the FFmpeg libraries used to link the clients. Run these commands from the repository root. [Combined build instructions](../../upstream/media.md)

```sh
TX=ports/ffmpeg/avutil/tx_codelets
COMPARE=ports/ffmpeg/avutil/compare_client.py
python3 "$TX/check_fft.py" --stock "$BUILD/stock" --vive "$BUILD/vive" --work "$BUILD/check-fft"
python3 "$TX/check_dct.py" --stock "$BUILD/stock" --vive "$BUILD/vive" --work "$BUILD/check-dct"
python3 "$COMPARE" "$TX/transform_fenv.c" --stock "$BUILD/stock" --vive "$BUILD/vive" --work "$BUILD/check-dct-fp"
python3 "$COMPARE" "$TX/transform_fenv.c" --stock "$BUILD/stock" --vive "$BUILD/vive" --work "$BUILD/check-fft-fp" --argument fft
```

The public FFT client exercises portable and host-selected dispatch. The DCT client records admission, in-place and out-of-place execution, strides, gain, mutated input and output. The floating-point client records sample bits, `errno` and sticky exception flags at each call. Its FFT mode includes a 1031-point prime so it also exercises coefficient generation during execution.

The float and double DCT preprocessing exports disable SLP vectorization, the compiler pass that packs separate scalar expressions into SIMD lanes. On the tested Xeon, packing the real and imaginary components of an inverse rotation changed their results under directed rounding. Loop vectorization stays enabled so the compiler can process independent rotations together, as the M5 build does. [Build flags](build.py)

## Isolate a difference

- For an odd-factor mismatch, compare the individual checked butterflies with the pinned FFmpeg template. For x86-64 assembly dispatch, use the fixed-size and split-radix clients on a Linux host with the corresponding instruction sets enabled. [Odd factors](check_factors.py) · [x86 fixed-size FFT](check_x86_fixed.py) · [x86 split radix](check_x86_radix.py)
- For MDCT, the direct client checks the transform and its coefficients, the FFT-backed client checks strided samples, and the full inverse client compares the middle half with the selected half transform. Separate Linux x86-64 clients exercise AVX2 pre- and post-rotation and the public registration. [Direct MDCT](check_mdct_naive.py) · [FFT-backed MDCT](check_mdct_fft.py) · [Full inverse MDCT](check_full_imdct.py) · [Fused x86 rotations](check_mdct_fused.py) · [Public x86 MDCT](check_mdct_x86.py)
- To exercise a real consumer, build both players with SDL2 and run `ports/ffmpeg/play/registered/visualizer_check.py`. It compares the spectrum display through FFplay's selected AVTX callbacks and SDL drawing operations. Bink DCT audio, Windows Media Voice and the BM3D filter exercise the cosine transforms inside the decoder and filter pipelines. [FFplay build and visualizer commands](../../play/registered/README.md)

```sh
python3 "$TX/check_factors.py" --stock "$BUILD/stock"
python3 "$TX/check_mdct_naive.py" --stock "$BUILD/stock" --scratch "$BUILD/check-mdct"
python3 ports/ffmpeg/play/registered/visualizer_check.py --build "$BUILD" \
  --sdl-prefix "$SDL_PREFIX" --work "$BUILD/check-visualizer"
```

The combined build keeps the original stock product available. The DCT comparison also builds a native control in its work directory. It recompiles just `tx_int32.o` with the stock build's own recipe and the package's arithmetic corrections. In the unmodified inverse DCT, subtracting two `int32_t` samples can overflow before their product is widened. FFmpeg's `TXUSample` makes that subtraction wrap. The runner reports how many transcript bytes the native corrections changed before comparing the corrected control with Surface. [Comparison runner](check_dct.py) · [Native correction](dct-difference.patch)

On the tested Xeon, Clang 18 compiled the original two-point float FFT to an SSE packed subtraction that also touches two unused lanes. In a direct reproducer, changing only those incoming lanes from finite values to infinities raised `FE_INVALID` with identical live inputs and outputs. When diagnosing an exception in a larger transform, record the CPU, compiler and selected child so you can inspect the instruction that raised it.
