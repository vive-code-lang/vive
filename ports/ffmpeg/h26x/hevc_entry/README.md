# HEVC slice entry and wavefront decoding

`--enable-libvive-hevc-entry` connects the registered HEVC decoder to four Surface procedures. They read slice-header entry points, convert raw byte lengths into unescaped row spans, select the serial or wavefront path, and run coding-tree blocks. [Pinned FFmpeg implementation](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/hevc/hevcdec.c) · [Registration patch](ffmpeg.patch)

Each emulation-prevention byte inside an entry shortens its end before the next position is considered. The offset worker preserves partial output on malformed tables. The scheduler admits dependent slices, builds the reference lists and initializes row state. When the stream enables wavefront parallel processing, each row waits for the preceding row to advance far enough. A failing row publishes the shared error and wakes waiters. The native adapter supplies FFmpeg’s allocator, atomic and thread-progress operations, hardware dispatch, and codec functions for CABAC, sample-adaptive offset, the coding quadtree and filtering. [Entry points](offsets.vive) · [Scheduling](scheduling.vive) · [Coding-tree-block workers](row.vive)

## Reproduce

Run from the repository root with `archive` set to the pinned source archive and `samples` to the upstream FATE sample directory.

```sh
port=ports/ffmpeg/h26x/hevc_entry
build=/tmp/vive-hevc-entry
python3 "$port/build.py" stock --archive "$archive" --out "$build"
python3 "$port/build.py" vive --archive "$archive" --out "$build"
python3 "$port/check_points.py" "$build/stock" "$build/link/libvive_hevc_entry.a"
python3 "$port/check.py" "$build/stock/ffmpeg" "$build/vive/ffmpeg" \
    "$samples"/hevc-conformance/{WPP_A_ericsson_MAIN_2,TILES_A_Cisco_2,DSLICE_A_HHI_5}.bit
make -C "$build/vive" SAMPLES="$samples" fate-hevc
```

The direct control compiles the pinned entry parser, offset arithmetic and slice scheduler. It checks cursor movement, partial array writes, refused allocations and progress initialization. The public comparison uses one and four slice threads. Intact streams run through the FFmpeg command. Truncated streams run through an AVCodec client that fills new picture buffers with the same bytes on every allocation. Stock FFmpeg can otherwise return different checksums across runs for the same unfinished picture.
