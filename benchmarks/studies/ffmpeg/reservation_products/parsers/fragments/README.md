# FFmpeg registered parser fragments

Seven actual FFmpeg parsers exercise `ff_combine_frame` with the original elementary streams. The contiguous schedule offers the complete bounded prefix at once. The fragmented schedule repeats 1, 2, 3, 5, 8, 13, 21, 34, 55, 144, 233, 377 and 610 bytes, with real FFmpeg padding for every submission. Each parse flushes at EOF. The three registrations are upstream C, the previous external checked append, and the checked append compiled inside the parser caller.

```sh
CACHE=/tmp/vive-reserved-formats
SOURCES=$CACHE/historical/sources
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build parser-fragments \
    --cache "$CACHE" --sources "$SOURCES" --archive /path/to/n8.1.1.tar.gz \
    --tool official-archive=/path/to/ffmpeg-8.1.1.tar.xz --jobs 6

./benchmarks/bench study ffmpeg-port-parser-fragments --cache "$CACHE" --rounds 6
./benchmarks/bench study ffmpeg-parser-fragments-ir --cache "$CACHE" --repeats 2
```

Preparation restores the original checked source and the shared Lean 4.19.0 issuer from public Git and the retained differences, then builds independent FFmpeg 8.1.1 official-release and pinned-Git SDKs. `--tool official-stock=PATH` and `--tool git-stock=PATH` can supply configured static builds. `--tool issuer-core=PATH` can reuse the exact recovered Core and nativeC. `--input media=DIR` accepts the seven original elementary streams offline. The normal build retrieves the public inputs and regenerates the media.

The default timer makes four registered parse-and-flush passes over up to 131,072 bytes. `VIVE_PARSER_ORIGINAL_REPEATS=1` selects the original per-source and per-codec group sizes. The untouched clock reports group wall and process CPU nanoseconds. Qualification compares each complete ordered parser trace and all emitted frame bytes to the frozen independent stock observations. A separate installed public caller checks full ADX, MP3 and H.264 streams in 29-byte fragments.

| Input | Original bytes | Public source or generator |
| --- | ---: | --- |
| MP3 | 239,970 | FATE MPEG audio `extra_overread.mp3` |
| ADPCM ADX | 37,260 | The two complete audio chunks in FATE Sega FILM `film/op-partial.cak`, with the ADX header count set to its 33,088 available samples |
| H.264 | 155,598 | The project's complete 24-picture `stream(8, 1, 8)` phase fixture |
| PNG | 26,802 | Three 64×64 frames from the original FATE Lena PPM, encoded by FFmpeg 8.1.1 |
| QOI | 34,188 | The same three original frames encoded as QOI |
| MLP | 16,374 | The original 0.16-second stereo FATE `luckynight.wav` interval encoded at 48 kHz |
| MPEG-2 video | 126,949 | The first six video frames copied from FATE `matrixbench_mpeg2.lq1.mpg` |

All seven public reconstructions matched the complete historical elementary streams byte for byte. The source filenames used by the public FATE mirror and the original FFmpeg commands are in [media.py](media.py). [H.264 generator](../../../../../../ports/ffmpeg/h264_mc_chroma/fixtures.py)

The original registered stock/previous/selected instruction counts were 123,889, 320,230 and 206,950 for the 131,072-byte MP3 fragment schedule. The freshly configured seven-parser SDKs observed 119,668, 306,466 and 208,919 on both source distributions in two repeats. Callgrind counted instructions while `ff_combine_frame` was active, including its callees. The original comparison used the historical broad FFmpeg builds. The replay uses its bounded SDK configurations and retains their own counts. [Guest instruction receipt](ir-xeon.json.gz) · [Registered timings](registered-xeon.json.gz)

The preceding port and original issuer are `ff4078534545975636b19739b790edbaad074970`. The caller-local port is `9dea78c9707c4b811109d9ca9e333125a11a61e9`. The `core/` compiler and runtime match across these two revisions. The source delta, original checked module and previous ABI are restored by [study.json](study.json), [port.patch](port.patch) and [prior.patch](prior.patch). The small [clock delta](clock.patch) recovers the original group wall/process CPU client. [Independent original output witnesses](oracles.json)

The frame-combining algorithm derives from FFmpeg `libavcodec/parser.c`, copyright 2003 Fabrice Bellard and Michael Niedermayer, under LGPL-2.1-or-later. The staged port includes its original NOTICE. Other original Vive code uses Apache-2.0 WITH LLVM-exception. Public FATE media retain their upstream terms and are obtained during preparation.
