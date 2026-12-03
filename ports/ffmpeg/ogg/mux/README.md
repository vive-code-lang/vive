# Registered Ogg muxers

`--enable-libvive-ogg-mux` runs Surface for the five FFmpeg 8.1.1 muxers sharing `oggenc.c`, `ogg`, `oga`, `ogv`, `opus` and `spx`. It also installs the shared `avpriv_split_xiph_headers` implementation used by Ogg, Matroska and the Vorbis decoder.

- [streams.vive](streams.vive) admits the six supported codecs, initializes stream clocks, chooses unique serials, manages header ownership and handles reinitialization and cleanup. Vorbis and Theora borrow their identification and setup headers from codec extradata. [xiph.vive](xiph.vive) splits both extradata encodings and preserves partial results on refusal.
- [headers.vive](headers.vive) builds the FLAC, Speex, Opus and VP8 identification packets and comment envelopes. Dictionary and chapter serialization uses the [shared Vorbis-comment API](../comments/comments.vive).
- [packets.vive](packets.vive) publishes identification pages before optional headers, accepts packets, restarts eligible logical streams on metadata changes, and handles flush and trailer calls.
- [pages.vive](pages.vive) computes codec granules, splits and combines packets, sorts buffered pages by their end timestamps, writes lacing tables and computes the Ogg CRC across the header and original payload. Queue nodes stay live through AVIO callbacks. The drain reads the next link after the callback returns.

The [registration tables](registration.vive) supply the five public descriptors, codec defaults, extension fallbacks, option definitions and class name at build time. FFmpeg supplies the native struct offsets and callback addresses. The `*_host.h` files connect checked workers to FFmpeg’s AVStreams, dictionaries, packet references, page buffers and AVIO context.

## Check a build

Run the [combined builder](../../upstream/media_build.py) with the pinned FFmpeg archive. Given its two configured build directories, these commands compare the native and Surface paths.

Use the [paired build directories and scratch path](../../libraries.md#choose-the-build)
(`STOCK`, `CHECKED` and `WORK`) from the repository root.

```sh
python3 ports/ffmpeg/ogg/mux/headers_check.py "$STOCK" "$CHECKED" --out "$WORK/ogg-headers"
python3 ports/ffmpeg/ogg/mux/packets_check.py "$STOCK" "$CHECKED" --out "$WORK/ogg-packets"
python3 ports/ffmpeg/ogg/mux/streams_check.py "$STOCK" "$CHECKED" --out "$WORK/ogg-streams"
python3 ports/ffmpeg/ogg/mux/registration_check.py "$STOCK"
```

The stream check accepts `--corrected-source` for faults and signed-limit cases where pristine FFmpeg has undefined behavior or drops allocation errors. To construct that reference, start with the pinned `libavformat/oggenc.c` under the same relative path in a temporary directory and apply the following patches in order from historical revision `a8a2e0dd3acf11e9aec66296d569c1103a82d1f4`, under `ports/ffmpeg/ogg/`.

1. `mux_buffer/native-granule-mask.patch`
2. `mux_packet/native-granule-shifts.patch`
3. `mux_packet/native-packet-arithmetic.patch`
4. `mux_queue/native-page-allocation.patch`
5. `mux_data/native-page-duration.patch`
6. `mux_page/native-serial.patch`

The static descriptors matched at 224 enabled format/configuration combinations spanning reduced builds, optional encoders and small-build names. The M5 registered build matched pristine FFmpeg in 31 codec header cases, 10 comment envelopes, four header-only muxes, 832 Xiph calls and eight stream initialization histories. Eight public packet histories produced the same 296 pages and 7,546,247 bytes. Seven allocation histories and 32 signed-clock histories matched the corrected C reference. Ten upstream FATE targets passed for both the default stock build and the full-feature relink with the two checked objects, covering Ogg chained FLAC, Opus and Vorbis, Theora and VP8 demuxing, Vorbis chapters and Ogg muxing.
