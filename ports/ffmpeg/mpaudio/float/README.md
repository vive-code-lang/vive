# Registered Layer III binary32 DSP

Both registered Layer III decoders share the checked packet reader. In
`mp3float`, Surface also requantizes the spectral coefficients, computes joint stereo,
antialias butterflies, the hybrid inverse transform and DCT32, and applies the
32-sample synthesis window. Fixed and float stereo share the band traversal and cutoffs. Each uses
its own sample arithmetic. The hybrid transform advances each overlap buffer on
normal and concealed granules. FFmpeg owns the public frames.
[Stereo](../stereo.vive) · [Hybrid IMDCT](imdct/granule.vive)

The scalar build probe measures whether the FFmpeg C compiler contracts a
multiply and add, and whether it negates a completed dot product. These choices
affect rounding and the sign of an exactly zero sample. The probe honors
`CFLAGS`. Cross builds can run it with `TARGET_EXEC`. When the target
executable cannot run, FFmpeg retains its scalar window and antialias
callbacks. The checked window also implements the x86 SSE partial sums and
the AArch64 NEON order, which alternates two fused products at each tap.
[Arithmetic probe](scalar_order.c) · [Checked window](window.vive)

The selected DCT32 callback determines the checked butterfly ordering. [DCT32](dct32/dct32.vive) supplies a new block. Checked code reads
that block and the previous ring history without modifying either. The adapter
commits both copies of the block, the next ring offset and the strided PCM
only after the whole slot succeeds. FFmpeg retains its original callbacks for
a refused floating environment.
[Requantization](requant.vive) · [Butterfly](butterfly.vive) · [Window](window.vive) · [Registration](../registered.patch)

In the original Linux x86-64 qualification, 19 MPEG-1/2/2.5 files matched stock in 152 public decoder
comparisons and 76 FFmpeg commands. These covered fixed and float decoders,
packed and planar frames, hardware dispatch and forced scalar dispatch.
The public client compared packet positions, clocks, skip/discard metadata,
decoded frame properties, complete PCM and release counts. The checked float
decoder ran 25,196 antialias operations and 453,600 synthesis windows across
the public comparisons. Float DSP observation starts after stream discovery.
The eight official upstream MP3 FATE tests passed. [Per-input results](registered-results.json)

The fixed-point entries used the compiler and runtime from `e7c2ebc4`.
The ordinary float DSP was separately built and linked with the compiler and
runtime from `4a1b8c3`, then `f48c20ca`. All public traces, PCM comparisons,
FATE statuses, refusal controls and mutation counts matched between these
releases. The published receipt uses `f48c20ca`, which corrects admission
when an unmasked x87 exception is already pending.

The checked requantizer reads the signed Huffman lines and the stock tables.
Big-value pairs share their first exponent. Count1 lines use their own.
Small coefficients preserve the table's binary32 bits, including their sign.
Escape coefficients reuse the fixed decoder's power calculation, followed by
one checked signed-magnitude conversion to binary32. All 576 results are
published together. The decoder retains the decoded lines for native replay
if the current floating environment refuses the conversion.

On `f48c20ca`, the pre-stereo observer compared 3,628,224 binary32 values
and all 3,628,224 exponents across 6,299 granules. FFmpeg retains three old
subblock gains when a long block omits these fields. The checked parser
initializes them. This differed on 38 granules across two LAME inputs. Every
active metadata field, spectral word, public frame and PCM byte matched.
Negating just the checked escape conversion changed 834,483 of 999,936 output
bytes on `compl.bit`. Injecting upward rounding refused the conversion
before publication, and the following frames still matched stock exactly.
[Stage observer](spectrum.py) · [Requantization results](requant-results.json)

The direct ASan/UBSan test compared 384 windows, including all 16 circular
offsets and both channel strides, and 256 antialias granules. The instrumented
public client also exercised the registered float decoder and the checked
exports. Changing only the checked butterfly subtraction altered 625,184 bytes
of the 999,936-byte `compl.bit` float output. Changing only the window
subtraction altered 272,256 bytes. An injected upward rounding mode refused
one active antialias granule and one window before publication. Restoring the
caller’s mode let FFmpeg use its original callbacks, and the following packets
and output remained byte-exact. [Direct controls](registered_dsp_probe.c) ·
[Registered observer](observe.c)

The original arm64 study used the IEEE scalar-region prototype at `3d11f3dd`.
Its captured `compl.bit` coefficient pair distinguishes a fused low result
of `c3c56f64` from the x86 split result `c3c56f63`. Both ordinary binary32
procedures reproduce that distinction. The original arm64 region experiment remains available independently. [ARM arithmetic](antialias.md)

## Reproduce the registered checks

Use the current Core checkout for both decoders. `SAMPLES` contains the seven
upstream MP3 conformance streams, extra-overread sample, three minimp3
intensity vectors and the LAME inputs. The grader also generates a synthetic
8 kHz intensity-stereo stream. [Fixture preparation](../registered.md)

```sh
python3 ports/ffmpeg/mpaudio/build.py --mode both --archive "$FFMPEG_ARCHIVE" \
  --native-c "$CORE/.lake/build/bin/nativeC" --out "$WORK/release"
python3 ports/ffmpeg/mpaudio/float/check.py --stock "$WORK/release/stock" \
  --checked "$WORK/release/vive" --float-core "$CORE" \
  --float-revision "$COMPILER_REVISION" --samples "$SAMPLES" \
  --work "$WORK/check" --report "$WORK/results.json"
```
