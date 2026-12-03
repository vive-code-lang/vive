# Format selection and probing

FFmpeg asks this code which format to use when the caller supplies a name, URL, MIME type or a prefix of the input. The Surface implementation walks the registered formats in their original order, combines scores, resolves ties, skips ID3 headers and chooses the default codec. For buffered input it grows the probe window, reads through AVIO, and restores the bytes so the demuxer can read them again.

Configure with `--enable-libvive-format-registry`. The ordinary `libavformat/format.o` calls seven checked procedures in [selection.vive](selection.vive). The host exposes FFmpeg's format records, per-format probe callbacks, URL decomposition, allocation, logging and I/O. The ID3 header reader is shared with the metadata parser.

The [registry client](check.c) exercises the public registry and probe API against a statically linked stock or selected build. It compares selection and codec scores, ID3 and extension boundaries, short reads, I/O failure, and the data visible after a probe.

For an unexpected demuxer, compare the probe prefix and scores before inspecting [stream discovery](../demux/README.md). If the URL cannot be opened at all, inspect the [protocol registry](../protocols/registry/README.md) first.
