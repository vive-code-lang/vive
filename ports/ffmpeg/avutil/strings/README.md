# libavutil string search and character decoding

The `avstrings` provider uses Surface's bounded ASCII prefix comparison
for `av_strstart`, `av_stristart`, `av_stristr` and `av_strnstr`. Its
case comparisons return FFmpeg's signed byte difference. The name and list
matchers preserve the distinct FFmpeg grammars used for format selection
and protocol allowlists.

`ff_utf8_scalar` serves both public `av_utf8_decode` and the standalone
ffprobe writer. It returns the consumed width, decoded scalar, whether to
publish that scalar, and validity. This distinguishes malformed continuation
bytes from overlong encodings and from scalars rejected by policy after a
complete structural decode. Through the C API, an empty input preserves the
scalar and cursor. The flags control historical large encodings, surrogate
values, noncharacters and XML control bytes.

`make fate-avstring` covers upstream's libavutil cases. Run the public
differential on the stock and checked shared libraries for offset, byte and
flag comparisons.

```sh
python3 ports/ffmpeg/avutil/strings/check.py "$STOCK_LIBAVUTIL" "$SURFACE_LIBAVUTIL"
```
