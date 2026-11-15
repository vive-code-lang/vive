# Registered Layer III binary32 DSP on x86-64

FFmpeg 8.1.1's registered `mp3float` decoder can use Vive for spectral
requantization, antialiasing and the 32-sample synthesis window. The profile uses the rounding order of
the pinned GCC x86-64 build. Each antialias butterfly rounds its two products
before adding or subtracting. The SSE window accumulates four partial sums,
whereas the scalar window accumulates samples in the order of the upstream C
routine.

The decoder's selected DCT32 supplies a new block. Checked code reads
that block and the previous ring history without modifying either. The adapter
commits both copies of the block, the next ring offset and the strided PCM
only after the whole slot succeeds. FFmpeg retains its original callbacks for
a refused floating environment. Stereo, IMDCT and DCT32 remain upstream.
[Requantization](requant.vive) · [Butterfly](butterfly.vive) · [Window](window.vive) · [Registration](registered.patch)

On Linux x86-64, 19 MPEG-1/2/2.5 files matched stock in 152 public decoder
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
procedures reproduce that distinction. The checked arm64 FFmpeg run belongs
to the separate region study. [ARM arithmetic](antialias.md)

To reproduce, set `STOCK` to an unmodified 8.1.1 build with the MP3 decoders
and PCM muxers, `FIXED` to the built Core at `e7c2ebc4`, `FLOAT` to the
built Core at `f48c20ca`, and `WORK` to an isolated directory. Use the
absolute Core directories containing `.lake/build/bin/nativeC` and `runtime`.
The Linux corpus uses FFmpeg's seven MP3 conformance streams, the extra-overread
sample, three minimp3 intensity vectors at `ea99364f`, one authored intensity
stream and seven LAME 3.100 encodes. [Fixture preparation](../registered.md)

```sh
python3 ports/ffmpeg/mpaudio/build.py --mode vive --archive "$FFMPEG_ARCHIVE" \
  --native-c "$FIXED/.lake/build/bin/nativeC" --runtime "$FIXED/runtime" \
  --float-core "$FLOAT" --out "$WORK/release"
python3 ports/ffmpeg/mpaudio/float/check.py --stock "$STOCK" \
  --checked "$WORK/release/vive" --float-core "$FLOAT" \
  --float-revision f48c20ca7404696cc14e44456789ba74cd2b1ce2 \
  --samples "$SAMPLES" --work "$WORK/check" --report "$WORK/results.json"
```
