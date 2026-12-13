# Reusing the DIB header and std.le in the ICO demuxer

The [standalone client](../source.vive) and this three-module version implement
the same FFmpeg packet rewrite. The [entry](ico_bitmap.vive) owns palette and
bitmap policy. The [DIB module](dib_fields.vive) owns the header type and field
offsets. Both import the same ordinary [std.le](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/std/le.vive).
The public result keeps the same three native word outputs. The Source API now
names the depth and palette domains in their defining module.

At `521a13e8a`, both normal Surface call modes passed the original 15 byte
histories (30 Reference, 60 native) and eleven registered ICO histories apiece.
The direct and application commands exited 0. The complete saved application
reports compared byte for byte with the standalone receiver, including every
packet, stream field, terminal status and worker counter. These are reused
inputs. The previous frontend at `1dfdd5d81` rejected this graph with `S_VIEW`
(exit 2).

## Authored and loaded source

Counts use tiktoken 0.12.0 and the exact UTF-8 files, including comments and
whitespace. Each file was tokenized individually and counted once. The API
rows count the complete public CLI output, including its fingerprint.

| Scope | Bytes | cl100k | o200k |
|---|---:|---:|---:|
| Standalone application, also its full source graph | 1,520 | 426 | 422 |
| Modular entry alone | 1,165 | 311 | 308 |
| DIB defining module | 583 | 179 | 177 |
| Modular application, both authored files | 1,748 | 490 | 485 |
| Complete modular graph, including std.le | 2,540 | 728 | 723 |
| Standalone public API response | 440 | 154 | 150 |
| Modular public API response | 539 | 187 | 178 |

The entry shrank by 114 o200k tokens. Including the new DIB module raised
the application from 422 to 485 tokens. The complete modular graph cost 723.
Reusing std.le removes the local endian loops, but the application still
handles the library's recoverable result at each write and exports nominal
types from the DIB module. Keep the original receiver as the compact
single-client example. These counts measure authored files and API text;
agent prompts, edit attempts, runtime and compilation time were outside the
comparison.

### Which change accounts for the difference?

Two additional clients vary the endian implementation and the location of the
header independently. Each passed the same 15 direct byte histories in both
call modes and produced the full standalone FFmpeg report byte for byte.

| Header location | Endian routines | Application (o200k) | With dependencies (o200k) |
|---|---|---:|---:|
| Same module | Local | 422 | 422 |
| Same module | std.le | 410 | 648 |
| Separate DIB module | Local | 497 | 497 |
| Separate DIB module | std.le | 485 | 723 |

For these four spellings, moving the header into a public module adds 75
authored tokens with either codec. Using std.le saves 12 authored tokens
at either module boundary. Its 238-token dependency raises total loaded
source by 226. For this single consumer, the shortest application to maintain
uses std.le with a private header in the entry module. The standalone has the
smallest full graph. A new consumer of the header would change the comparison.
The [control sources and observations](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/ico-module-controls-20261113.tar.gz)
include complete public reports. After restoring `ico-module-controls`, run its
`saved.py --recount` to recheck both tokenizers.

## Replay

Vendor the maintained source into an isolated import root. Both checks use
the same independent expectations and registered demuxer as the standalone
qualification. Build the pinned FFmpeg as described in the [parent guide](../README.md).

```sh
project=$(mktemp -d)
mkdir -p "$project/std"
cp surface/tests/algorithms/ico-bitmap/modules/*.vive "$project/"
cp surface/std/le.vive "$project/std/"
python3 surface/tests/algorithms/ico-bitmap/check.py --source "$project/ico_bitmap.vive"
python3 surface/tests/algorithms/ico-bitmap/integration.py "$FFMPEG_SOURCE" "$FFMPEG_BUILD" \
  --source "$project/ico_bitmap.vive" --report /tmp/ico-module-observations.json
```

The [Darwin comparison](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/ico-record-module-cost-20261113.tar.gz)
retains both observer reports, the frozen packet expectations, four source
files, API replies, process exits and per-file counts. Inspect the saved runs
with the standard library. Recounting the tokens also requires tiktoken 0.12.0.

```sh
python3 scripts/artifacts.py restore ico-record-module-cost --from release
packet=.research-cache/evidence/pattern-in-scope/ico-record-module-cost-20261113
python3 -O "$packet/saved.py" "$packet"
python3 "$packet/recount.py"
```
