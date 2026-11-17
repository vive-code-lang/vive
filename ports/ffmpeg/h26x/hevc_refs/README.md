# HEVC reference pictures

`--enable-libvive-hevc-refs` replaces FFmpeg 8.1.1’s HEVC reference-picture manager as one translation unit. The registered decoder, frame-threading API and hardware acceleration hooks keep their original ABI. [Pinned FFmpeg implementation](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/hevc/refs.c) · [FFmpeg adapter](hevc_refs_adapter.h)

The decoded picture buffer holds pictures needed for prediction or output. A picture can serve both purposes. Surface counts pending access units across layers, selects the smallest signed picture order count, writes or discards it, and clears only the output flag. A subsequent frame can still use it for prediction. At a queue write failure, Surface releases the output reference and returns the original error. [Buffer management](dpb.vive)

Frame allocation reserves a slot, attaches side data, obtains the pixel and reference-list buffers, retains the picture parameters and unwinds those operations on failure. Alpha layers share the base picture’s alpha buffer. A missing reference gets neutral pixels with the original format’s padding and subsampling. FFmpeg provides the AVFrame, AVBuffer, RefStruct, allocator and thread-progress operations. [Allocation](alloc.vive) · [Plane ownership and layout](planes.vive)

For each picture, Surface constructs its short-term, long-term and inter-layer reference sets. For each slice, it orders the two prediction lists, applies stream-specified modifications and resolves the collocated picture. These paths also determine which missing references can be synthesized and when corrupted input must be refused. [Picture reference sets](rps.vive) · [Slice reference lists](slice.vive)

## Reproduce

Run these commands from the repository root. Set `archive` to the pinned FFmpeg source tarball and `samples` to the official FATE sample directory.

```sh
port=ports/ffmpeg/h26x/hevc_refs
build=/tmp/vive-hevc-refs
python3 "$port/build.py" stock --archive "$archive" --out "$build"
python3 "$port/build.py" vive --archive "$archive" --out "$build"
python3 "$port/check.py" "$build/stock" "$build/vive" \
    "$samples"/hevc-conformance/{BUMPING_A_ericsson_1,LTRPSPS_A_Qualcomm_1,RPS_A_docomo_4}.bit
python3 "$port/tests/alloc_faults.py" "$build/stock" "$build/vive"
make -C "$build/vive" SAMPLES="$samples" fate-hevc
```

The differential runs both public decoders on intact streams and streams with a reference picture removed. It compares per-frame checksums, timestamps, exit status and diagnostics. A second client sends 512 two-layer buffer states through FFmpeg’s output API, including write failures, ties, grain pictures, queue pressure, discard and drain.

The allocation test injects failures at each resource acquisition and compares ownership at rollback with the pinned code. It covers new and synthesized pictures and alpha planes backed by different buffers.
