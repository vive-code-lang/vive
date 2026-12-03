# FFmpeg in Vive

Use `vive-ffmpeg` to convert media with the standalone command. To run a Vive
codec or filter inside the usual `ffmpeg`, `ffprobe` or `ffplay`, enable its
provider in a build of [FFmpeg 8.1.1](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1).
An enabled provider replaces specific operations behind FFmpeg's public API.
The component guide identifies those operations and the work delegated to
upstream libraries, host code or a device.

## Build and run

Encode one sample of silence with the standalone G.711 encoder. From the
repository root, use Python 3.11+, the [Core toolchain](../../core/README.md#try-it),
Clang and `ar`. Build the Core exporter with `./dev build nativeC`. The
example generates its own input and needs no FFmpeg build.

<!-- vive:run -->

```sh
OUT=$(mktemp -d)
APP=$(python3 ports/ffmpeg/build.py --audio-only --out "$OUT")
printf '\000\000' > "$OUT/silence.s16le"
"$APP" -f s16le -ar 8000 -ac 1 -i "$OUT/silence.s16le" -f mulaw "$OUT/silence.ul"
od -An -tx1 "$OUT/silence.ul" | tr -d ' '
```

```text
ff
```

The input contains one signed 16-bit sample in little-endian order. `-ar 8000`
and `-ac 1` describe the raw mono stream. The output contains one byte, `ff`,
the μ-law code for zero. Use `-` as a filename to connect stdin or stdout.
[Checked encoder](g711.vive) · [File and pipe adapter](main.c)

For the standalone image and video paths, install zlib headers and libraries
and omit `--audio-only`. For the client that calls FFmpeg's demuxers and
codecs, [build with `--ffmpeg-build`](transcode/README.md#build-a-linked-client).
Each command guide lists the accepted options for its build.

## Find a command or component

| Task | Guide |
| --- | --- |
| Read a media stream as it arrives | [WAVE](wave/README.md#streaming-input), [FLAC input](flac_stream.md), [FLAC output](flac_output.md), [animated PNG](apng/CLI.md) |
| Inspect files or packets | [Standalone `vive-ffprobe`](probe/README.md) and the [packet reader linked to libavformat](packet_probe/README.md) |
| Play audio or video | [`vive-ffplay` and SDL](play/README.md) |
| Copy compressed packets or process decoded frames | [Remux](remux/README.md), [decode and filter](transcode/README.md), [encode](encode/README.md), [decode and re-encode](recode/README.md) |
| Find a decoder, encoder or parser | [Codec guide](codecs.md) |
| Find container, filter, conversion or device code | [Library and container guide](libraries.md) |
| Build upstream tools with Vive providers | [Prepare the source and compiler](upstream/README.md#prepare-the-source-and-compiler), [combined build](upstream/media.md#build-and-compare), [command option handling](fftools/README.md) |

## Check the port

For a change to the standalone audio command, build the stock reference and
compare it to the executable above. The reference builder downloads the pinned
source into `.research-cache/ffmpeg` and configures the formats used by the
audio suite. It needs `curl`, `tar`, Make and NASM on x86.

```sh
python3 ports/ffmpeg/reference.py
python3 ports/ffmpeg/check.py --vive "$APP" --report "$OUT/audio.json"
```

The [checker](check.py) compares samples and WAVE framing against stock,
including file and pipe paths. It reports malformed-input refusals separately
because stock can recover audio from some of those inputs. For other changes,
choose a test that reaches the operation you edited.

| Change | First check |
| --- | --- |
| QOI packet boundaries or Vorbis comparison logic | `make PYTHON=python3 test-ffmpeg-unit` runs the [Python tests](tests/unit/). |
| Exported QOI or BMP procedure | `make PYTHON=python3 test-ffmpeg-bindings` calls the generated C ABI from [binding tests](tests/bindings/). |
| Registered QOI decoder or encoder | [Build both configurations](upstream/QOI.md#reproduce), then run `make PYTHON=python3 test-ffmpeg-upstream` with the build directories as specified in the [test map](../../docs/repository-architecture.md). |
| Registered provider used by a tool | [Rebuild Vorbis through its public caller](vorbis/README.md#build-and-iterate), [compare outputs](vorbis/README.md#qualify) and [replay a mismatch](../observations.md). |
| Several providers in one executable | [Compare the configured builds](upstream/media.md#build-and-compare), including the affected commands and upstream's FATE regression targets. |

## Language work

The [language study](language.md) traces media operations to changes in Vive,
including borrowed byte windows for scanlines and multiple results for the
FLAC decoder. The [authoring pilot](authoring/README.md) records source size
and first-submission results. For execution cost, use the [timing studies](../../benchmarks/studies/ffmpeg/README.md)
and identify whether the timer covers a worker, a codec session or a command
including I/O.

## Remaining coverage

Use the [porting criteria](PORTING.md) to choose the next operation and the
[registration inventory](results/inventory.md) to locate the original FFmpeg
declaration. The [November 18 combined qualification](checkpoints/2026-11-18/combined-988.md)
records the enabled packages, verified calls, software FATE results and
remaining C functions for three specific builds. A passing test establishes
the behavior of the paths exercised in that configuration. Check the
[definition audit](definition-audit.md) when the question is which source
bodies still implement that behavior.
