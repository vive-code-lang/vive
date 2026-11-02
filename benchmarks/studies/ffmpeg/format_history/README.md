# Registered CAF and AMR clients and streaming FFprobe

These four studies build stock and checked products from FFmpeg 8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Preparation happens outside the clocks. The Xeon receipts retain the individual paired observations and the complete-output checks. [Historical source inventory and licensing](sources/README.md)

| Study | Measured work | Qualification |
| --- | --- | --- |
| `ffmpeg-command-ffprobe-stream` | Stock FFprobe and the original buffered and streaming standalones emit packet CSV for 64 KiB and 16 MiB. Separate count commands measure Linux peak RSS at 1 MiB and 64 MiB. | All 4 and 1,024 rows match independently derived offsets, timestamps, durations and sizes. Stock and streaming also return the first row before EOF on the original 8 MiB pipe. [Xeon results](probe-stream-xeon.json.gz) |
| `ffmpeg-command-caf-variants` | The original linked client times file open/close, public output context setup, dictionary copy, header/trailer writing, and two MOV channel atom paths. | Stock and checked products match all seven full packet listings and CAF remuxes and both complete MOV files. The 88,389-byte long-metadata input publishes 31 key bytes and 1,023 value bytes, then reads the next two tags. The FATE AMR CAF contains 284 original packets and 4,145 bytes. [Xeon results](caf-variants-xeon.json.gz) |
| `ffmpeg-command-amr-format` | The original C caller times six registered probe inputs. Separate FFprobe processes count 116 NB/WB packets and emit the original codec, rate and packet-count JSON. | Six score oracles cover magic, raw input and repeated TOCs. Complete packet JSON and byte-exact 2,171/4,356-byte remuxes qualify stock and both selected link modes. [Original probe caller](original/amr_probe.c) · [Xeon results](amr-format-xeon.json.gz) |
| `ffmpeg-command-amr-parser` | The original C timer allocates, feeds, flushes and closes the registered parser. The two source forms compare stock, external and embedded linkage separately. | Both bands cover mono 1/13/1,024-byte fragments and stereo 61-byte fragments. Each arm matches the original calls, frames, bytes, total duration and total bitrate, plus the complete conformance trace. [Original parser timer](original/amr_parser.c) · [Xeon results](amr-parser-xeon.json.gz) |

The streaming FFprobe sources are `ee13241c7` and `6dfaa2727`. The Xeon run used their original Core issuer `d0ad6bf54`. Stock and streaming each peaked at 15 MiB on the 64 MiB file. Whole-file buffering reached 66 MiB. Linux wait4 also reports the spawning process's memory floor on the smaller input.

The CAF client uses the registered source at `7b79c014f` with issuer `f88f5f1a8`. Its bounded cookie input combines the original modern 24-byte cookie form with the retained 128-packet ALAC period. The later MOV clock at `d4a14b340` uses the same checked channel selector and FFmpeg adapter for these PCM cases. [Retained ALAC period](../fixtures/alac-128.caf)

The early CAF writer copied both admitted NUL-terminated fields into one checked row. Its report measured 1.305× stock CPU time. The transient source was unavailable in the original Git release and retained build artifacts. A separate reconstruction restores the documented 1,024-byte stack/heap cutoff and single row write in the selected archive. On the same long-key input, twelve balanced Xeon blocks measured 1.307× stock for that reconstruction and 0.998× for the published borrowed writer. All three produced 1,193 bytes per timed call and the same complete 3,467-byte CAF remux. [Checked intermediate copy](caf_copy.vive) · [FFmpeg control build](caf_copy.py) · [Paired measurements](caf-variants-xeon.json.gz)

The AMR callback timers are the original source from the `2026-10-30-amr-registered-clang` and `2026-10-30-amr-parser-checked-state` workdir evidence groups at `c69a5113b6` and `b5d0b91583`. The public checkout contains both source forms and the checked compiler. The parser's original timing used 350 or 1,800 complete streams per process. The retained bounded Xeon run used 128 streams and twelve balanced triples for each of the eight profiles in each source form. [Original per-stream observations](original/amr-observations.json)

## Run

Supply the FFmpeg 8.1.1 archive, Lean 4.19.0 and a native C compiler. The CAF media is fetched from the pinned FATE mirror on demand. Pass `--media /path/to/4.75k.amr` to reuse a local copy. [FATE source](https://github.com/luke-cha/fate-suite/blob/2ce757f11e2c5fbf74ff470bb3db71212f2dc7fa/audio/amr_nb/4.75k.wav)

```sh
products=/tmp/vive-format-products
sources=$products/format-sources
study=benchmarks/studies/ffmpeg/format_history/prepare.py
shared=benchmarks/studies/ffmpeg/prepare.py
python3 "$shared" compiler issuer-probe issuer-f88 --sources "$sources"
python3 "$study" stage probe-stream caf-variants amr-format amr-format-first amr-parser amr-parser-first --sources "$sources"
python3 "$study" compiler amr-format --sources "$sources"
for row in "probe-stream issuer-probe" "caf-variants issuer-f88" \
           "amr-format issuer-amr" "amr-format-first issuer-amr" \
           "amr-parser issuer-amr" "amr-parser-first issuer-amr"; do
    set -- $row
    core="$sources/$2/core"
    python3 "$study" build "$1" --cache "$products" --sources "$sources" --archive "$FFMPEG_ARCHIVE" \
        --core-tools "$core" --native-c "$core/.lake/build/bin/nativeC" --cc /usr/bin/clang
done
for profile in ffprobe-stream caf-variants amr-format amr-parser; do
    ./benchmarks/bench study "ffmpeg-command-$profile" --cache "$products" --rounds 6
done
```

Use `--rounds 0` to qualify output without running a timing cohort. `--iterations` sets the number of complete AMR streams or CAF API calls in one timed process. The raw AMR timer scales its repetitions with the cost of the probe. `--cpu` pins a Linux run.
