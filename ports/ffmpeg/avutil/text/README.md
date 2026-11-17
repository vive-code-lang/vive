# FFmpeg tokenizers

`av_get_token` skips leading FFmpeg whitespace, removes single quotes and
backslash escapes, and leaves the caller on the delimiter. An escape or a
closing quote protects trailing whitespace through that position.
`av_strtok` instead splits on any delimiter byte, writes a NUL in its place
and updates the caller's save pointer. The Surface workers share the same
256-bit delimiter set. Literal delimiters can use `ff_token_copy` directly
without allocating a string.

The `--enable-libvive-tokens` build option substitutes these workers in
`libavutil/avstring.o`. The C adapter allocates and resizes the returned C
string and translates indices into pointers. It reads the delimiter set
before mutably borrowing the input for `av_strtok` so the strings may alias.

Run `make fate-avstring` in each FFmpeg build. The public differential takes
stock and candidate shared libavutil paths and compares decoded tokens,
cursor positions, in-place writes, saved pointers and allocation refusal.

```sh
python3 ports/ffmpeg/avutil/text/check.py "$STOCK_LIBAVUTIL" "$SURFACE_LIBAVUTIL"
```
