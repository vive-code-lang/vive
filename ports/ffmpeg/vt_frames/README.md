# CoreVideo frames

The registered VideoToolbox device uses [formats.vive](formats.vive) to negotiate FFmpeg pixel formats and CoreVideo range variants. [pool.vive](pool.vive) creates the pixel-buffer pool. [mapping.vive](mapping.vive) locks a buffer, exposes its planes to an AVFrame, and releases the lock when the last mapped reference is destroyed. Upload and download use the same map. [attachments.vive](attachments.vive) propagates pixel aspect ratio, chroma position, colour and gamma, including removing stale attachments from a reused pixel buffer.

Build FFmpeg with VideoToolbox enabled and add `--enable-libvive-vt-frames` to select the Surface implementation. CoreVideo and CoreFoundation retain ownership of their native buffers, dictionaries and SDK symbols.

On macOS, compare a pinned stock and checked build with:

```sh
python3 ports/ffmpeg/vt_frames/check.py /path/to/stock /path/to/checked
```

The check exercises each advertised combination of software format and range, uploads and downloads patterned pixels, maps frames, and applies changing metadata to the same native pixel buffer. The [VideoToolbox session check](../vt_bitstream/tests/hardware/) also compares downloaded pixels from real compressed streams.
