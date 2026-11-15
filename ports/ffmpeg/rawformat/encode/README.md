# Elementary output muxers

FFmpeg 8.1.1 registers 35 elementary output formats whose sole format callback is `ff_raw_write_packet`. The checked Vive writer borrows the packet, admits its byte range and passes that range to one synchronous `avio_write`. A zero-length packet still reaches AVIO. The callback returns zero after the write. AVIO records sink errors for the public write or trailer to report. Vive supplies the default audio, video and subtitle codecs, public flags and stream-admission flags for all 36 descriptors in `rawenc.c`. Each named `u32` row is checked and materialized by one `nativeC tables` invocation at build time.

FFmpeg owns the descriptor layout, codec payloads, timestamps, packet references, interleaving and I/O buffering. [Checked writer](write.vive) · [FFmpeg adapter](rawenc_vive.h)

The same checked file supplies the public muxer names, descriptions, filename extensions and MIME strings. A `u8` table accepts quoted bytes without a trailing terminator. `rawvideo_extensions`, for example, contains `"yuv,rgb"`. The adapter emits a static C string, and FFmpeg still controls the `CONFIG_SMALL` descriptions. `--control rawvideo-extension` selects rawvideo for a `.viveraw` output filename. `--control h261-mime` selects H.261 for `video/x-vive-h261`. The DATA muxer uses the checked stream count and declares its failure class, log level and message in the same module. `--control data-error` selects FFmpeg’s invalid-data return; `--control data-level` emits the count diagnostic at warning level.

The `--control default-codec`, `--control h261-default` and `--control mjpeg-default` builds each change one format’s preferred encoder to FFV1. Supply their directories to `roles/grade.py` with `--default-codec-build`, `--h261-default-build` or `--mjpeg-default-build` to compare implicit encoding against explicit FFV1.

## Build

Use a built Vive Core checkout and an FFmpeg 8.1.1 source tree. The archive is freestanding and the checked writer is opt-in.

```sh
python3 ports/ffmpeg/rawformat/encode/build.py --core "$CORE" --out "$WORK/link"
git -C "$FFMPEG_SOURCE" apply "$VIVE/ports/ffmpeg/rawformat/encode/ffmpeg.patch"
mkdir -p "$WORK/ffmpeg"
(cd "$WORK/ffmpeg" && "$FFMPEG_SOURCE/configure" --enable-libvive-rawenc \
    --extra-cflags="-I$WORK/link" --extra-ldflags="-L$WORK/link" && make ffmpeg)
```

## Bitstream filters and ADX trailers

The checked registration catalog supplies the filter name, match rule, and optional arguments. For example, OBU declares the `always` rule, the `av1_metadata` filter and `td=insert`. The three NAL muxers declare `non_annex_b`.

The H.264, HEVC and VVC muxers ask Vive whether the first packet needs conversion to Annex B. A packet shorter than five bytes or beginning with a three- or four-byte start code passes through. The AV1 OBU muxer always requests temporal-delimiter insertion. FFmpeg installs the selected filter and owns its packet state.

The ADX trailer computes the sample count in Vive. A seekable output with a representable count patches four bytes at offset 12 and restores the original output position. Pipes keep the encoded header. FFmpeg owns buffered writes and reports any latched AVIO error.

## Compare the registered writers

The comparison uses a stock FFmpeg 8.1.1 build with the output formats enabled, its unmodified demuxers, official FATE samples, and an FFmpeg executable built with libcodec2. The AVS3 elementary parser does not provide display dimensions. The fixture helper wraps its original access units in Matroska with the PartyScene reference dimensions. [AVS2 input](https://github.com/pkuvcl/avs2stream/blob/96065ae3d3f940ebad5a0b84251b3cf27ecf201c/ES/BasketballPass_416x240_50_ra/test.avs2) · [AVS3 input](https://github.com/uavs3/avs3stream/blob/e9fcc4eac77061213c8fb07c87a8a1106fb66fe8/ES/PartyScene_832x480_50_ra/test.avs3)

```sh
port="$VIVE/ports/ffmpeg/rawformat/encode"
python3 "$port/build.py" --core "$CORE" --stock-build "$STOCK" --out "$WORK/build"
"$WORK/build/avs3-wrap" "$AVS3" "$WORK/party-scene.mkv" 832 480
python3 "$port/roles/fixtures.py" --stock "$STOCK/ffmpeg" --system "$CODEC2_FFMPEG" \
    --samples "$FATE_SAMPLES" --work "$WORK/inputs" --avs2 "$AVS2" --avs3 "$WORK/party-scene.mkv"
python3 "$port/roles/grade.py" --cases "$WORK/inputs/cases.json" --build "$WORK/build" \
    --work "$WORK/grade" --codec2-decoder "$CODEC2_FFMPEG"
```

The harness compares file and pipe bytes against the original demuxer's packet payloads. It exercises empty packets, timestamp rescaling, wrong codec admission, retained packet storage, interleaved writes, immediate and deferred I/O errors. Its source control removes the first byte of each nonempty packet before writing it. [API client](roles/packet.c) · [Differential checks](roles/grade.py)

## Linux x86-64 results

The 35 registered muxers wrote 4,414,747 original bytes from 261 packets. Stock and checked outputs matched in 213 CLI cases and 315 API scenarios. For every muxer the changed writer removed exactly one byte per nonempty packet. GCC and Clang sanitizer runs also checked three admitted byte ranges, four out-of-bounds refusals before I/O and a refused synchronous write. [Results by format](results-linux.json)

All 53 configured upstream FATE commands that explicitly selected one of the covered formats with `-f` passed in stock and checked FFmpeg. The changed writer failed 51 of those comparisons. A separate build from the FFmpeg 8.1.1 tarball enabled all 35 muxers, imported `vive_rawenc_packet` from `libavformat/rawenc.o`, and copied genuine S16BE and S8 inputs exactly. [Upstream test results](results-linux.json)

| Complete stream | Packets | Encoded bytes | Decoded bytes |
| --- | ---: | ---: | ---: |
| AVS2 BasketballPass | 100 | 90,590 | 14,976,000 |
| AVS3 PartyScene | 500 | 2,389,381 | 299,520,000 |
| EVC Akiyo | 300 | 34,071 | 45,619,200 |

Stock and checked FFmpeg reproduced each input bitstream. The independent davs2, uavs3d and xevd decoders reproduced the same 900 pictures for the originals and both outputs. With the raw AVS3 input, FFmpeg refused the header before the packet callback in all three arms, including the source control. [Complete-stream comparisons](results-linux.json)
