# Dolby Vision metadata decoding

FFmpeg's registered HEVC decoder passes Dolby Vision RPU NALs to [the Surface packet reader](container.vive). The same reader accepts the unaligned EMDF payload used by AV1. The [RPU decoder](rpu.vive) reads sequence information and checks the terminator and CRC. It updates the cached [reshaping curves](mapping.vive), [color metadata](color.vive) and [extension blocks](extensions.vive) in bitstream order. [Context operations](context.vive) preserve the stream configuration across a flush and retain shared references across frame threads. [Metadata attachment](metadata.vive) transfers the decoded metadata to an AVFrame.

The adapters project FFmpeg structures and bitreader cursors, acquire refcounted storage, render FFmpeg diagnostics and call its CRC primitive. The default color record remains the address-stable native constant exposed by libavcodec.

Build stock and checked FFmpeg from the pinned 8.1.1 archive and run from the Vive repository root.

```sh
python3 ports/ffmpeg/h26x/dovi/build.py stock --archive "$archive" --out "$out"
python3 ports/ffmpeg/h26x/dovi/build.py vive --archive "$archive" --out "$out"
python3 ports/ffmpeg/h26x/dovi/check.py "$out/stock" "$out/vive" "$samples"
python3 ports/ffmpeg/h26x/dovi/tests/metadata.py "$out/stock" "$out/link"
make -C "$out/vive" fate-hevc SAMPLES="$samples" THREADS=4 THREAD_TYPE=frame
```

The [decoder check](check.py) compares frame checksums and public HDR side data on five profile 5, 7, 8.1 and 8.4 samples. It extracts the actual RPU payloads and compares the stock and checked decoder's diagnostics, return values, active mapping references, cache contents and extension blocks after each call. It exercises stateful replay, truncation, bit mutations, strict error flags and the AV1 EMDF wrapper. The [metadata check](tests/metadata.py) compares allocation failures, shared reference lifetimes, variable extension-block strides and zero-copy frame attachment.
