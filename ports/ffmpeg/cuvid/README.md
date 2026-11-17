# CUVID decoders

FFmpeg’s ten CUVID decoders share one CUDA parser, decode pool and presentation queue. Registered callbacks enter Surface at startup, when the SDK reports a new sequence or picture, when FFmpeg sends or receives a packet, and on flush and close.

| Source | Responsibility |
| --- | --- |
| [lifecycle.vive](lifecycle.vive) | Open or borrow a CUDA device and frame pool, configure the parser, flush buffered frames and release resources |
| [sequence.vive](sequence.vive) | Accept sequence headers, negotiate pixel formats, reuse or recreate the decoder, and size its queues |
| [capability.vive](capability.vive) | Query each supported depth and check the stream’s format and dimensions |
| [packet.vive](packet.vive) | Apply backpressure, timestamp packets, handle end-of-stream and queue deinterlaced fields |
| [output.vive](output.vive) | Drive hardware and software output, copy pitched planes, and restore display order and field timestamps |
| [format.vive](format.vive) | Translate SDK format IDs, crop and align geometry, size allocations, and parse crop/resize options |

The host headers bind FFmpeg and NVIDIA structures and call their allocation, parsing and device APIs. Enabling `libvive-cuvid` uses the same checked code for AV1, H.264, HEVC, MJPEG, MPEG-1, MPEG-2, MPEG-4, VC-1, VP8 and VP9. The target SDK and GPU determine which coded formats can decode.

```sh
python3 ports/ffmpeg/cuvid/check_dispatch.py --stock /tmp/stock --vive /tmp/checked
python3 ports/ffmpeg/vp9/device/check.py --stock /tmp/stock --vive /tmp/checked --samples /tmp/fate-suite --device cuda --selector 0 --decoder vp9_cuvid
```
