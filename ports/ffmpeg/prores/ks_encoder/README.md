# Kostya ProRes encoder

The `prores_ks` registration reads its option names, defaults, ranges and formats from Surface tables. Checked procedures select quantization matrices, gather macroblocks, run the 10-bit integer forward DCT, choose slice quantizers, and write complete frame packets. Both software encoders use the same transform and entropy codeword definitions. The FFmpeg adapter borrows frame planes and binds packet allocation, slice-thread scheduling, diagnostics and worker storage. [Registration](options.vive) · [Frame encoding](frame.vive) · [Rate selection](rate.vive) · [Forward DCT](../forward_dct.vive) · [Codewords](../encode_bits.vive)

Rate estimation preserves FFmpeg's adaptive codebooks, DC distortion accounting, alpha run estimates and preference for the later predecessor on equal trellis scores. Alpha emission writes every run bit. The encoder measures the exact size of a plane when its destination fills, then grows the packet and retries. Stock FFmpeg 8.1.1 can abort on high-entropy input at 128 bits per macroblock. [Coefficients](coefficients.vive) · [Alpha](alpha.vive)

For interlaced heights of the form `32n+1`, the last coded macroblock can start at the nominal end of a field. FFmpeg 8.1.1's edge-extension code can read before its scratch rows. Surface takes the last backed row of each field. The comparison encodes explicitly padded fields with stock FFmpeg, then checks all packet bytes after accounting for the original display height. [Plane geometry](packet.vive) · [Macroblock gathering](transform.vive)

Build the combined FFmpeg provider with `ports/ffmpeg/upstream/media_build.py`. To build just this provider, run `python3 ports/ffmpeg/prores/ks_encoder/build.py "$PREFIX"` from the Vive repository. Apply `ffmpeg.patch` and then `ks_common.patch` to FFmpeg 8.1.1. Configure FFmpeg with `--enable-libvive-prores-ks --extra-cflags=-I"$PREFIX" --extra-ldflags=-L"$PREFIX"`, using an absolute prefix. Its shared scan orders, codebooks, initializer and packet-header functions also serve other ProRes callers. This comparison exercises the software encoder. [Scan orders](../scans.vive) · [Adaptive codebooks](../codebooks.vive)

```sh
python3 ports/ffmpeg/prores/ks_encoder/check.py --stock "$STOCK_BUILD" --vive "$VIVE_BUILD"
```

The check compares encoder help and packet payloads, timestamps, durations and flags for fixed and adaptive quantizers, chroma formats, alpha widths, field order, matrix selection and clipped slice boundaries. The low-budget noise case checks payloads against the original C encoder with additional packet storage. Pass `--report PATH` for per-case packet sizes.
