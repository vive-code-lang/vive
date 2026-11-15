# AIFF and AIFF-C PCM stream copy

Use `vive-aiff` to copy or remux one uncompressed PCM stream between raw audio and AIFF/AIFF-C. It supports signed big-endian 8-, 16-, 24- and 32-bit PCM, little-endian 16-bit PCM, unsigned 8-bit PCM, and big-endian IEEE float32 and float64. The covered layouts have one to eight channels and an integer sample rate. FFmpeg 8.1.1’s original registered AIFF demuxer, muxer, codecs and FFprobe are the comparison programs. [Upstream reader](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/aiffdec.c) · [Upstream writer](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/aiffenc.c)

```sh
vive-aiff -f s24be -ar 48000 -ac 3 -i audio.pcm -c:a copy -f aiff audio.aiff
vive-aiff -f aiff -i audio.aiff -c:a copy -f s24be pipe:1
vive-aiff -f aiff -i audio.aiff -c:a copy -metadata title=Example -f aiff copy.aiff
vive-aiff -f s24be -ar 48000 -ac 3 -i pipe:0 -c:a copy -aiff_finite 1 -f aiff pipe:1
vive-aiff --probe audio.aiff
```

The CLI requires an explicit stream copy. It supports raw input rate and channel count, one stream selection, file names or standard pipes, and the four native AIFF text tags `title`, `author`, `copyright` and `comment`. AIFF-to-AIFF remux preserves the supported input sample format and tag. It spools the PCM so metadata found after the sound chunk can be written into the new header. The standalone binary uses POSIX I/O and the shared checked CLI’s descriptor-safe output helper. It links no libav library. [CLI](command.c) · [Build and exports](build.py)

In the combined FFmpeg build, `--enable-libvive-aiff-metadata` selects the checked text writer in the registered AIFF muxer. It shares the standalone writer’s chunk IDs and padding calculation. FFmpeg owns the dictionary and AVIO stream, so odd-length values can be written with their existing terminating NUL. [Checked writer](write_metadata.vive) · [FFmpeg integration](metadata.patch)

## File and pipe behavior

| Destination | What is written |
| --- | --- |
| Seekable file | The writer patches the FORM size, COMM frame count and SSND size after the final PCM byte and optional pad. |
| Default standard pipe or named FIFO | All three fields remain zero, as in stock FFmpeg. The first header and complete PCM blocks can be read before the raw-input writer closes. Stock FFprobe rejects this placeholder header even when the bytes are later copied into a file. |
| Standard pipe or named FIFO with `-aiff_finite 1` | The output is byte-identical to stock seekable output and decodes with stock FFmpeg. A regular PCM file supplies its length up front. An input pipe is spooled until EOF so its finite size can be written. |

The reader accepts odd, padded chunks and SSND offsets, and skips unknown chunks at their declared boundaries. Seekable input can place SSND before COMM or put metadata or channel layout after the sound. On a pipe, the registered reader needs COMM before SSND and finishes header discovery when it reaches sound. The checked reader follows the same discovery behavior and verifies physical trailing extents. It refuses a truncated packet, a missing pad, an impossible offset and a COMM sample count inconsistent with SSND. A late error may follow packets already delivered. The truncation fixture returns its first 8,192 PCM bytes and refuses the incomplete final packet. [Checked record parsing and packet schedule](container.vive) · [Checked header and metadata writer](mux.vive) · [Descriptor I/O and packet delivery](stream.c)

For each packet, the checked schedule derives the first sample and duration from its immutable byte offset and PCM block alignment. The time base is `1/sample_rate`; the largest packet holds a whole number of samples within 4,096 bytes. The normal probe projection matches FFprobe’s filled PTS, DTS and key flag. `--probe-raw` matches `-fflags +nofillin`, where the registered AIFF reader supplies duration, leaves PTS and DTS absent, and reports `___` flags. Text and channel-layout fields come from the chunks actually discovered on the specified input. FFmpeg’s custom eight-channel order is preserved in the projection and omitted by the remuxer as stock does. [Probe projection](probe.c) · [Qualified stream, packet and metadata values](macos-qualification.json)

The checked profile covers PCM and the stock CHAN forms emitted for default three- through eight-channel raw inputs. It recognizes `sowt`, `raw `, `fl32`, `fl64`, `twos`, `NONE`, `in24` and `in32`. Compressed codecs, ID3, embedded pictures, arbitrary channel-description arrays, seeking by timestamp and the full libavformat API are outside this profile.

## Reproduce

Run from the repository root. Set `CORE` to a built Core tree and `STOCK` to a build directory containing the registered FFmpeg and FFprobe 8.1.1 commands. The measured Mac run used compiler and runtime revision `07ba3363cd5da14675a82a273c0977d19c17fa09`. Stock was built from `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The ordinary and sanitized builds produced identical qualification JSON. The fixtures cover eleven format, layout and duration combinations, nine wire variants and fourteen malformed files, plus hardlink, FIFO, whole-packet and held-open-writer behavior. [Commands, statuses and build arms](macos-run.json) · [Stock build record](../results/io/image2/macos-build.json) · [Functional oracle](check.py)

```sh
BASE=.research-cache/ffmpeg/aiff-port
for arm in pinned pinned-san; do
    san=
    if [ "$arm" = pinned-san ]; then san=--sanitize; fi
    python3 ports/ffmpeg/aiff/build.py --native-c "$CORE/.lake/build/bin/nativeC" \
        --runtime "$CORE/runtime" --out "$BASE/$arm" $san
    python3 ports/ffmpeg/aiff/check.py --app "$BASE/$arm/vive-aiff" --stock-build "$STOCK" \
        --work "$BASE/check-$arm" --report "$BASE/check-$arm.json"
done
python3 ports/ffmpeg/aiff/bench.py --app "$BASE/pinned/vive-aiff" --stock-build "$STOCK" \
    --work "$BASE/timing" --report "$BASE/timing.json"
```

## Whole-command measurements

On an Apple M5 Max running macOS 26.7.1, 16 balanced pairs per cell measured 192 commands. Each command started a fresh process. Mux wrote a seekable file in the warm filesystem cache. Demux extracted PCM to `pipe:1` backed by `/dev/null`. Each arm first produced byte-identical AIFF and raw PCM. The table gives median elapsed milliseconds and the median paired stock/checked ratio. It includes startup, open, read, write and close. [Raw block observations, commands and quartiles](macos-timing.json) · [Timing harness](bench.py)

| PCM bytes | Command | Stock ms | Checked ms | Paired stock/checked |
| ---: | --- | ---: | ---: | ---: |
| 16,388 | mux | 7.508 | 5.511 | 1.320 |
| 16,388 | demux | 7.029 | 5.277 | 1.308 |
| 1,048,588 | mux | 7.423 | 6.031 | 1.210 |
| 1,048,588 | demux | 8.173 | 5.741 | 1.279 |
| 8,388,612 | mux | 10.142 | 10.077 | 1.024 |
| 8,388,612 | demux | 11.457 | 7.550 | 1.530 |

The focused CLI and the full registered FFmpeg binary have different startup costs. The 8 MiB mux’s paired interquartile interval spans 0.981–1.117. This cohort measures command performance, including those differences.

## Authorship and integration

The same implementation author read the upstream source, wrote the Core and C files, then built and tested them. There was no blinded C/Vive first-attempt trial for AIFF. Encoding each file independently with tiktoken 0.13.0 gives 3,608 `o200k_base` tokens for the checked container procedures and 4,749 for the native stream, CLI and public header. The probe projection, build and qualification sources have separate counts. These are file sizes in tokens. The earlier independent C/Vive trials retain their own workloads and results. [Counts and both tokenizers](source-cost.json) · [Counter](source_cost.py) · [Independent trials](../authoring/)

The production integration exports the eleven `aiff_*` procedures listed in `build.py`, links `command.c` and `stream.c`, and dispatches through `vive_aiff_requested` and `vive_aiff_command`. For a probe caller, `aiff_demux` visits a borrowed PCM span with position, first sample and duration, and returns owned metadata to be released with `aiff_clear`. [Host API](aiff.h)

Core’s `nativeC export` required at least one vacant word output. As a result, the FVER and PCM extent validators return the validated version and frame count even though their C caller only needs success or refusal. [Validators](container.vive) · [Calls](stream.c)
