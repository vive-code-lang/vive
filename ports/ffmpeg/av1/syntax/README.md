# AV1 coded-bitstream syntax

FFmpeg uses this grammar to read and write AV1 Open Bitstream Units (OBUs). Each Surface procedure describes a single traversal. The same field operation reads into an FFmpeg record or writes from it, so both directions use the same field order, widths, inferred values and bounds. The codec and MOV muxer link separate workers. MOV uses FFmpeg’s read-only profile, which omits metadata, padding and tile-list OBUs.

| Source | Responsibility |
| --- | --- |
| [sequence.vive](sequence.vive) | OBU headers, sequence features, color, timing and alignment |
| [frame.vive](frame.vive) | Frame-header grammar, reference validity and refresh, lossless state, and redundant-header comparison |
| [tiles.vive](tiles.vive) | Frame and render dimensions, reference selection, tile grids and tile groups |
| [controls.vive](controls.vive) | Segmentation, loop-filter deltas and skip-mode eligibility |
| [coding.vive](coding.vive) | Quantization, CDEF, restoration, transforms, global motion and film grain |
| [metadata.vive](metadata.vive) | HDR, scalability, T.35, timecode, unknown metadata, padding and tile lists |

The field bridge uses each native struct member’s width, signedness, offset and subscript shape. FFmpeg supplies the bit cursor, trace callbacks and buffer references. For example, a redundant header compares the exact number of saved bits, including the last partial byte. A cached read can retain the caller’s buffer, while a write without backing storage copies the encoded header. [Field operations](fields.vive) · [Native field bridge](av1_syntax_host.h) · [Frame buffer bindings](av1_syntax_frame_host.h)

## Build and test

The combined media build discovers the `av1-syntax` package. For a focused build, start at the Vive repository root with a built Core `nativeC`, a disposable FFmpeg 8.1.1 source checkout in `FFMPEG_SRC`, and the FFmpeg FATE sample directory in `FATE_SAMPLES`. [Registered package](../../upstream/packages/av1_syntax.py) · [Media build](../../upstream/media_build.py)

```sh
vive_root=$PWD
work=/tmp/vive-av1-syntax
PYTHONPATH=ports/ffmpeg python3 -m av1.syntax.build "$work/link"
git -C "$FFMPEG_SRC" apply "$vive_root/ports/ffmpeg/av1/syntax/ffmpeg.patch"
mkdir -p "$work/build"
cd "$work/build"
"$FFMPEG_SRC/configure" --disable-everything --disable-autodetect --disable-doc \
  --enable-ffmpeg --enable-ffprobe --enable-protocol=file,pipe \
  --enable-demuxer=av1,obu,ivf,mov --enable-parser=av1 --enable-decoder=av1,rawvideo \
  --enable-encoder=rawvideo,wrapped_avframe --enable-muxer=rawvideo,framecrc,ivf,obu,mp4 \
  --enable-bsf=av1_metadata,trace_headers --enable-libvive-av1-syntax \
  --extra-cflags="-I$work/link" --extra-ldflags="-L$work/link" --samples="$FATE_SAMPLES"
make ffmpeg ffprobe fate-cbs-av1
```

Use `ffmpeg -i input.ivf -c:v copy -bsf:v trace_headers -f obu output.obu` to inspect individual fields and their bit positions. FFmpeg’s `av1_metadata` bitstream filter exercises rewriting. The separate AV1 CBS provider handles OBU splitting, assembly and variable-length bit codes. Both configure options can be enabled together. [AV1 CBS provider](../cbs/build.py)
