# LZO1X decompression

[decode.vive](decode.vive) implements the public `av_lzo1x_decode` used by the Matroska demuxer and the NuppelVideo and CamStudio decoders. It reads LZO1X literal and match lengths, decodes each distance class, and returns FFmpeg’s error flags and remaining input and output lengths. A match can read bytes it just wrote, so it uses the checked [back-reference copier](../backptr/backptr.vive).

The C entry point lends the caller’s input and output with their documented padding. Overlapping bytes remain in the writable output. The checked decoder preserves FFmpeg’s four-byte literal store on short writes and observes any shared bytes when it reads the next token.

Run the public API differential and the upstream sample cases on the registered build.

```sh
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/lzo/check.c --stock "$BUILD/stock" --vive "$BUILD/vive" --work "$BUILD/lzo-check"
make -C "$BUILD/vive" fate-matroska-lzo-decompression fate-cscd fate-nuv-rtjpeg fate-nuv-rtjpeg-fh
```
