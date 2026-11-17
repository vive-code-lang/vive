# Print buffers and escaping

The libavutil AVBPrint API and `av_escape` use these Surface procedures.
[storage.vive](storage.vive) maintains two different lengths. The advertised
length counts every requested byte, including output refused by a full buffer
or a failed allocation. The stored prefix always fits with its terminator.
Initialization, growth, finalization and the count-only mode use the same
rules for inline, external and heap storage.

[format.vive](format.vive) drives `vsnprintf` and `strftime`. It retries
when the buffer can grow and handles `strftime`’s ambiguous zero result.
[escape.vive](escape.vive) implements the backslash, quote and XML modes.
For example, formatting an XML entity can leave a partial entity in the
old inline buffer before growth. An input that aliases those bytes observes
the write. A raw append or escape input inside a heap allocation follows
that allocation across growth. A formatting retry keeps the initial heap
alive through the last libc call because its format string, variadic arguments
or time fields may still refer to that storage. The C boundary provides the
public structure layout, allocators, variadic arguments and libc formatting.

The combined FFmpeg build enables `--enable-libvive-bprint`. Run
`make -C "$B/vive" fate-bprint` against its checked build tree. To compare
two shared libavutil builds, pass their libraries and executables to the public
ABI harness:

```sh
python3 ports/ffmpeg/avutil/bprint/check.py "$STOCK_AVUTIL" "$VIVE_AVUTIL" \
  --source "$B/src-stock" --commands "$B/stock/ffprobe" "$B/vive/ffprobe"
```

The harness compares the advertised length, capacity, backing storage,
pointer ownership and result bytes. It exercises repeated variadic calls,
time-format truncation, C-string aliases, allocation refusal and escapes.
The command comparison round-trips a filename containing XML metacharacters
through FFprobe’s real XML writer.
