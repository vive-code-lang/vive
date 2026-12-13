# Registered Matroska packet costs

`mkv-packet-fifo` times a two-packet queue using captured PCM16 and FLAC payloads. Each call allocates two nodes, moves the packet references into them, drains the queue in insertion order and frees the nodes. The driver computes a checksum and moves the packets back for reuse inside the timer. The runner divides the elapsed time per call by two to report nanoseconds per packet. [Case definition](../mkv_fifo/case.toml) · [Queue operations](../mkv_fifo/queue.vive) · [Driver](../mkv_fifo/workload.cpp)

Run from the repository root. The suite builds the Vive, C++ and Rust implementations against the same small C host and reads the checked-in packet data. [Suite setup and comparisons](../../../../../README.md) · [Host operations](packet.c)

```sh
./benchmarks/bench check mkv-packet-fifo
./benchmarks/bench run mkv-packet-fifo
```

## Packet ownership

`store_packet` takes an `EmptyEntry`. On success it returns a `HeldEntry`. On refusal it returns the empty node and the error code so `mkv_queue_push` can cancel the node.

Before timing, the driver creates a padded, reference-counted buffer for each payload. It checks all 15 adjacent pairs in the 16-packet fixture. A successful drain empties both source references and returns the original references in order. The driver also checks the first packet’s presentation timestamp and the second packet’s track. Sample timing cycles through adjacent pairs from a seed-selected starting position. [Packet layout and moves](packet.h) · [Pair operation](../mkv_fifo/batch.vive)

Two additional checks exercise the copy path before timing. For a packet with an unreferenced payload, insertion creates an owned copy and the driver checks its address and bytes. When the second insertion refuses that copy, the queue releases the first node, an external reference to its buffer survives, and the second source retains its payload. The caller’s output count retains its original value.

## Capture and full demuxer comparison

The fixture came from a four-second, two-track, 8 kHz Matroska file created with bitexact FFmpeg 8.1.1. `packets.bin` holds the first four PCM16 packets, followed by three groups of four FLAC packets starting at indices 0, 24 and 52. Each record carries a track, presentation timestamp, payload size and payload bytes. The archived capture script reproduces the selection with pinned `ffmpeg` and `ffprobe` binaries. [Fixture reader](corpus.hpp) · [Pinned FFmpeg revision](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1) · [Capture script](https://github.com/vive-code-lang/vive/blob/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/cases/ports/ffmpeg/formats/mkv_shared/capture.py)

The registered demuxer study measured a complete `av_read_frame` drain including container I/O and FFmpeg’s packet ABI. The frozen suite also documents lacing, frame sharing, frame adoption, fixture regeneration and the LGPL-2.1-or-later queue source. [Demuxer study](https://github.com/vive-code-lang/vive/blob/99965a595a6314276ab6f36feb25e65d23e443c3/ports/ffmpeg/matroska/delivery/timing.json) · [Frozen cases and capture instructions](https://github.com/vive-code-lang/vive/blob/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/cases/ports/ffmpeg/formats/mkv_shared/README.md)
