# Elementary output muxers

FFmpeg 8.1.1 registers 35 elementary output formats whose sole format callback is `ff_raw_write_packet`. The checked Vive writer borrows the packet, admits its byte range and passes that range to one synchronous `avio_write`. A zero-length packet still reaches AVIO. The callback returns zero after the write. AVIO records sink errors for the public write or trailer to report. FFmpeg owns the muxer descriptors, codec payloads, timestamps, packet references, interleaving and I/O buffering. [Checked writer](write.vive) · [FFmpeg adapter](rawenc_vive.h)

## Build

Use a built Vive Core checkout and an FFmpeg 8.1.1 source tree. The archive is freestanding and the checked writer is opt-in.

```sh
python3 ports/ffmpeg/rawformat/encode/build.py --core "$CORE" --out "$WORK/link"
git -C "$FFMPEG_SOURCE" apply "$VIVE/ports/ffmpeg/rawformat/encode/ffmpeg.patch"
mkdir -p "$WORK/ffmpeg"
(cd "$WORK/ffmpeg" && "$FFMPEG_SOURCE/configure" --enable-libvive-rawenc \
    --extra-cflags="-I$WORK/link" --extra-ldflags="-L$WORK/link" && make ffmpeg)
```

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
