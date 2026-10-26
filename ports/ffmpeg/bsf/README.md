# Checked FFmpeg packet filters

The `chomp` bitstream filter removes zero bytes from the tail of a packet. `dump_extra` prepends codec extradata to eligible packets, skipping duplicates. The default operates on keyframes, and `freq=all` operates on every packet. Both registered filters run checked Vive procedures for their byte policy and for the lifetime of each packet. The Matroska reader imports the same prefix policy. [Byte operations](packet.vive) · [Packet custody](custody.vive) · [FFmpeg registrations](ffmpeg.patch)

`BsfInput` holds the received reference. Chomp publishes that buffer with its shorter length. Dump-extra either moves the original reference to the caller or allocates a destination. The destination’s type changes from `BsfOutput<BsfDataOnly>` to `BsfOutput<BsfPropsCopied>` only after FFmpeg successfully copies timestamps, side data and opaque references. Filling the packet consumes the destination on success. A failure returns it to the checked caller for release along with the input. Both destination phases use the same disposal procedure. FFmpeg supplies the actual packet operations and lends bounded spans to the existing checked byte procedures. The native callback keeps its addresses private and permits one receive per invocation. [Native adapter](packet_io.h)

The public AVBSF test compares 612 packet shapes in each of three modes across pristine, production, diagnostic and sanitized builds. It checks EAGAIN, flush, EOF, nonzero data offsets, empty payloads, timestamps, duration, positions, side data and retained buffer identity. The registered command also matches stock output for files and pipes. The input MP4 contains distinct key and non-key packets. [Original byte-policy receipt](results.json) · [Fixture](check.py)

Nine custody cases check exact FFmpeg status, output bytes, and reference counts. One sets the allocator limit to a single byte and refuses the destination. Another allows a small destination while denying the 4 KiB side-data copy. An external payload reference and an opaque reference survive each failure and their release callbacks each run once. Seven invalid programs are rejected, including use after forwarding, publication before copying properties, and losing the destination on a refused property copy. A source-only change forced a normal 17-byte prefixed packet to reuse the original 12-byte buffer through the same registered FFmpeg objects. [Custody replay](custody_check.py) · [Captured status, calls and object imports](custody-results.json)

From the repository root, use the pinned FFmpeg archive and an already-built Core. The recorded run used compiler and runtime `e7c2ebc45bfce0c697e5b0c8776ea2830d7d6cf7`. The reference executable generates the MPEG-4/MP4 fixture.

```sh
python3 ports/ffmpeg/bsf/build.py --out "$base" --mode stock --core "$core"
python3 ports/ffmpeg/bsf/build.py --out "$base" --mode vive --core "$core"
python3 ports/ffmpeg/bsf/build.py --out "$base/hooks" --mode vive --test-hooks --core "$core"
python3 ports/ffmpeg/bsf/custody_check.py --stock-build "$base/stock" --vive-build "$base/vive" \
  --hooks-build "$base/hooks/vive" --core "$core" --revision "$core_revision" \
  --reference "$stock_ffmpeg_with_mpeg4_encoder" --out custody-results.json
```

The Vive implementations follow FFmpeg 8.1.1’s LGPL-2.1-or-later bitstream filters. The original chomp author is Alex Converse and dump_extradata is by Michael Niedermayer. The patch retains upstream notices. [FFmpeg chomp](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/bsf/chomp.c) · [FFmpeg dump_extradata](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/bsf/dump_extradata.c) · [Upstream licenses](../upstream/licenses/)
