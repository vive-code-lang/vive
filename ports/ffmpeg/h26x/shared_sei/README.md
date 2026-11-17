# Shared AVC, HEVC and VVC supplemental messages

FFmpeg’s three video decoders share a metadata record. One SEI message can replace a reference-counted payload, update a few fields, or attach data to later frames. The Surface provider implements the five entry points in `libavcodec/h2645_sei.c`. [Dispatch](dispatch.vive) · [Field decoding](metadata.vive) · [Registered and unregistered user data](userdata.vive)

Context replacement follows FFmpeg's acquisition order, including the number of retained buffers after a failed allocation. Frame and stream metadata use the same side-data conversion. The Surface code fills ambient-viewing data before handing its buffer to FFmpeg. FFmpeg can keep its existing packet metadata and release the offered buffer during that call. [Context lifetime](context.vive) · [Shared side data](side_data.vive) · [Frame output](frame.vive)

FFmpeg supplies allocation, references, bit-reader access, frame side-data APIs, and nested payload services for captions, dynamic HDR and AFGS1. The shared SEI provider can be selected independently of the codec-specific readers and payload providers.

```sh
python3 ports/ffmpeg/h26x/shared_sei/build.py stock --archive "$ARCHIVE" --out "$BUILD"
python3 ports/ffmpeg/h26x/shared_sei/build.py vive --archive "$ARCHIVE" --out "$BUILD"
python3 ports/ffmpeg/h26x/shared_sei/check.py "$BUILD/stock" "$BUILD/vive" --samples "$FATE" --asan
```

On Apple arm64, the five unchanged FFmpeg entry points matched stock on 1,080 stateful calls, including 96 allocation refusals and 73 malformed payloads. Both builds passed the five corresponding upstream FATE tests and matched frame CRCs and ffprobe metadata for 368 frames from AVC, HEVC and VVC streams. AddressSanitizer confirmed that the Surface path preserves existing packet-preferred ambient metadata on frames and codec contexts. The separate user-data comparison covers 2,664 payload, cursor and ownership observations. [Registered API and stream tests](check.py) · [User-data test](userdata_check.py)
