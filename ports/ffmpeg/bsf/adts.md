# AAC ADTS to AudioSpecificConfig

FFmpeg’s registered `aac_adtstoasc` callback now uses Vive to read each packet header, strip the seven- or nine-byte transport prefix, and build the first packet’s AudioSpecificConfig. A channel configuration of zero moves the first program configuration element into the side data. The reader and writer align independently before copying its comment. Subsequent packets borrow the original payload buffer and strip only their transport headers. [Checked header and PCE code](adts.vive)

The checked in-place packet operation releases the input when parsing or side-data allocation fails. The native adapter sets the first-frame flag only after the side data is attached. FFmpeg still supplies its AVPacket allocation and its shared MPEG-4 configuration validator for streams that arrive with extradata. The bounded reader rejects a truncated PCE before it publishes any packet. This case has a checked-only assertion. [Packet operation](custody.vive) · [Native AVPacket adapter](adts_io.h)

On Linux x86-64, stock, checked and ASan/UBSan clients each ran 3,656 packets across 3,615 initialized or rejected contexts. The matrix covers all four two-bit profiles, all frequency indices, all seven nonzero channel configurations, CRC and one to four blocks. Twenty-seven PCE shapes include three mixes of channel element counts, optional mixdown fields, and comments up to 255 bytes. The tests check side-data replacement, allocation failure followed by a successful first packet, preconfigured raw AAC, flush/EOF, timestamps, payload identity and exactly-once payload and opaque releases. Changing the checked object-type computation changed `1190` to `1990` through the registered callback. [Public packet probe](audio_probe.c) · [Linux results](results/linux-x86_64/adts.json)

The six command comparisons encoded 26 access units with pinned stock FFmpeg 8.1.1, then read the ADTS stream from a file and a pipe. Both implementations wrote the same 4,766 raw payload bytes and the same 5,629-byte M4A. Explicit filter selection and automatic insertion by the M4A muxer produced identical files. The raw result also matched the independently extracted access units. Reopening each M4A reproduced every packet size and its 1,024-sample PTS/DTS progression. The build enables the AAC parser so the stream-copy CLI recognizes the first AAC packet as a keyframe. The reference binary supplies the AAC encoder and its adjacent `ffprobe`. [Reproduction driver](adts_check.py)

```sh
python3 ports/ffmpeg/bsf/build.py --out "$base" --mode stock --core "$core"
python3 ports/ffmpeg/bsf/build.py --out "$base" --mode vive --core "$core"
python3 ports/ffmpeg/bsf/adts_check.py --stock "$base/stock" --checked "$base/vive" \
  --core "$core" --revision "$core_revision" --reference "$reference" --out "$base/adts.json"
```

The checked code follows the FFmpeg 8.1.1 filter by Alex Converse and its LGPL-2.1-or-later ADTS and PCE helpers. [Upstream filter](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/bsf/aac_adtstoasc.c) · [Upstream notices](../upstream/licenses/)
