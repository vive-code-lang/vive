# Local and nested URL protocols

FFmpeg's `file`, `pipe`, `fd`, `data`, `subfile`, `concat` and `concatf` registrations use the checked Surface procedures in this directory. FFmpeg continues to own its `URLContext`, native file descriptors, `AVOptions`, allocator, diagnostic output and nested URL dispatch.

- `file.vive` handles descriptor selection, block sizes, follow/EOF behavior, directory iteration, file operations, and streamed/seekable status. Its adapter maps the host's file types, permissions, directory entries and system calls.
- `data.vive` parses the MIME type and options, retains the URI or owns a decoded buffer, and copies only the requested bytes. Encoded data uses the public `av_base64_decode` ABI. For example, FFmpeg accepts `;B` as the `base64` option. Its allocation formula makes unpadded `MTI` deliver one byte and padded `MTI=` deliver two.
- `subfile.vive` handles open, extent, reads, relative seeks and child seek failures. It preserves the pinned release's signed-C-`int` clipping before adding the 64-bit base, including for sparse files larger than 2 GiB.
- `concat.vive` owns inline and quoted file-list parsing, child open/close sequencing, size accounting, reads across children, and seeks from each origin. `concatf` permits quoted newlines and escaped trailing spaces in a filename.

From the repository root, build the two configurations from the same FFmpeg 8.1.1 source archive and run the observer. Replace `/path/to` with the local paths.

```sh
python3 ports/ffmpeg/avformat/protocols/build.py stock --out /tmp/protocols --archive /path/to/ffmpeg-8.1.1.tar.gz
python3 ports/ffmpeg/avformat/protocols/build.py vive --out /tmp/protocols --archive /path/to/ffmpeg-8.1.1.tar.gz
python3 ports/ffmpeg/avformat/protocols/check.py /tmp/protocols
```

`check.py` calls the registered protocol callbacks in both libraries, so buffering cannot hide a short read or a seek. It exercises stock and candidate `ffmpeg` binaries through the data demuxer, stream copy, data muxer and pipe. The combined media build also checks which Surface symbols each original FFmpeg object calls.
