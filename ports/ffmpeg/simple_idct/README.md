# Direct inverse DCT calls

DV, WMV, VC-1 and the MPEG encoder can call FFmpeg's fixed inverse transforms directly. With `--enable-libvive-simple-idct`, the 14 entry points defined by FFmpeg 8.1.1 call Surface. This includes the 8-, 10- and 12-bit block, put and add operations, the 32-bit-coefficient MPEG-4 Studio put operation, and four compact transforms. [Pinned source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/simple_idct.c)

The ordinary 8×8 operations share the [integer transform](../idctdsp/simple.vive) with the IDCTDSP callback bank. Direct entries always request FFmpeg's scalar rounding and natural coefficient order. Pixel writes also preserve the intermediate rows that FFmpeg leaves in the caller's coefficient block. The [compact worker](compact.vive) uses the same eight-point basis with a four-point rotation for WMV's 8×4, 4×8 and 4×4 residuals. DV's 2-4-8 transform first separates two interleaved fields, then writes their rows at twice the destination pitch.

## Run

Set `FFMPEG_ARCHIVE` to the FFmpeg 8.1.1 source archive. Run from the Vive repository root.

```sh
out=/tmp/vive-simple-idct
for mode in stock vive; do
  python3 ports/ffmpeg/simple_idct/build.py "$mode" --out "$out" --archive "$FFMPEG_ARCHIVE" --core core
done
python3 ports/ffmpeg/simple_idct/check.py "$out/stock" "$out/vive"
python3 ports/ffmpeg/simple_idct/media.py "$out/stock/ffmpeg" "$out/vive/ffmpeg" --samples "$FATE_SAMPLES"
```

The M5 and Xeon Platinum 8573C builds each matched 2,784 direct calls across all 14 entry points, including the full modified coefficient blocks, pixel spans and surrounding padding. They also matched both encodes and 22 file/pipe comparisons (1,176 frames per build). The WMV3 controls include untouched conformance inputs and two variants selecting the decoder's historical transform. For HD DV in MOV, the checker uses the indexed file and extracts its elementary DV packets for the pipe.

M5 profiles confirmed 24,300 interlaced DV calls, 32,938 WMV 8×4 calls and 29,956 WMV 4×8 calls on the original WMV8 fixture. The alternate WMV3 stream invoked the 4×4 transform 36,467 times. MPEG-2 quantization scoring called the fixed in-place worker 12,080 times, and the MPEG-4 Studio fixture exercised its 10-bit, 32-bit-coefficient put worker 5,336 times. The Xeon executable that enabled both registrations linked one copy of the shared 8×8 worker.
