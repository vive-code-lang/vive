# Registered Matroska packet costs

From the repository root, run `./benchmarks/bench check mkv-packet-fifo` to check this workload or `./benchmarks/bench run mkv-packet-fifo` to time it. Maintained shapes: `mkv-packet-fifo`.

These cases replay bounded operations from the FFmpeg 8.1.1 Matroska demuxer experiments. The archive sources and literal packet tapes travel with the benchmark. A fresh clone can run them without the historical review refs or an FFmpeg installation.

| Cases | Operation and controls | Historical experiment |
| --- | --- | --- |
| `mkv-block-laces-xiph`, `mkv-block-laces-fixed`, `mkv-block-laces-ebml`, `mkv-block-laces-max256` | Read one real laced Block and publish every frame size and the payload offset. Inputs include two signs of EBML size difference, a two-byte difference, and the 256-frame boundary. | `045298cec:ports/ffmpeg/matroska/blocks/timing.json` |
| `mkv-packet-fifo` | Allocate and append two nodes, move the captured packets into the queue, drain in FIFO order, free the nodes and move the results back for reuse. The controls exercise unreferenced payload copying and cleanup when the second insertion refuses. | `99965a595:ports/ffmpeg/matroska/delivery/timing.json` |
| `mkv-frame-share`, `mkv-frame-adopt` | Share a block or restore a stripped FLAC header and adopt its padded buffer. Release the resulting reference on each call. The controls check source ownership, skipped frames and share refusal. | `4756f796a:ports/ffmpeg/matroska/frames/{fifo-timing,fifo-confirmation,frame-timing}.json` |

The archived checked procedures are LGPL-2.1-or-later. The lacing case retains the registered entry, its size/layout helpers, and the two EBML readers they call. The FIFO and frame cases retain the original procedures and declare their trusted host modules. Their common host performs aligned native allocations, payload copying, packet moves, reference allocation, atomic reference counting and release. It implements the payload-only operations exercised by this tape. The historical measurements included libavformat, the FFmpeg private packet ABI, container I/O and a complete `av_read_frame` drain.

The capture uses the original two-track, four-second, 8 kHz bitexact PCM16/FLAC mux at FFmpeg revision `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Its 63 PCM and 56 FLAC packets contain 82,918 payload bytes. `packets.bin` retains the first four PCM packets and three four-packet FLAC groups, starting at FLAC packets 0, 24 and 52. `laces.bin` contains the original Matroska test generator's complete wire blocks for these packets. The 256-frame block divides the first 1,024-byte PCM packet into 256 original four-byte spans.

To regenerate both original tapes, run the [historical capture script](https://github.com/vive-code-lang/vive/blob/ffe98f2/benchmarks/cases/ports/ffmpeg/formats/mkv_shared/capture.py) from the root of that revision. Supply the directory containing the pinned stock FFmpeg and ffprobe executables.

```sh
python3 benchmarks/cases/ports/ffmpeg/formats/mkv_shared/capture.py --ffmpeg-dir /path/to/ffmpeg-8.1.1/bin
```
