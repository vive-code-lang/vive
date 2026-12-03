# FFprobe

Three programs expose probe commands. Choose one by the fields you need and the libraries available at runtime.

| You need | Build | Reader |
| --- | --- | --- |
| WAVE, AIFF or Matroska metadata, including chapters and packet bytes | [Standalone `vive-ffprobe`](#standalone-vive-ffprobe) | Checked Vive readers, system libraries |
| Six packet fields from a stream in any configured container | [Packet-listing `vive-ffprobe`](../packet_probe/README.md) | FFmpeg demuxers, checked packet loop |
| The full FFprobe CLI, including decoded frames | [Registered `ffprobe`](registered/README.md) | FFmpeg demuxers and codecs, Surface reporting |

The standalone and packet-listing builds both produce an executable named `vive-ffprobe`. Use its build path in scripts.

## Standalone Vive ffprobe

From the repository root, build the [Core exporter](../../../core/README.md) and the standalone probe. Python's standard library can create an input with a known duration. This example writes 800 mono, 16-bit samples at 8,000 samples per second.

```sh
(cd core && lake build nativeC)
WORK=$(mktemp -d)
python3 ports/ffmpeg/probe/build.py --out "$WORK/probe"
PROBE="$WORK/probe/vive-ffprobe"
python3 - "$WORK/silence.wav" <<'PYTHON'
import sys
import wave

with wave.open(sys.argv[1], 'wb') as audio:
    audio.setparams((1, 2, 8000, 0, 'NONE', 'not compressed'))
    audio.writeframes(bytes(1600))
PYTHON
"$PROBE" -v error -show_entries stream=codec_name,sample_rate,duration -of json "$WORK/silence.wav"
```

The first `streams` entry reports `codec_name` as `"pcm_s16le"`, `sample_rate` as `"8000"` and `duration` as `"0.100000"`. Use `-show_packets` to inspect individual packets or `pipe:0` to read stdin. The probe buffers the input before publishing its report. A refused input exits with a nonzero status. Add `-show_error` to include the error code and message.

## Select fields and format the report

| Option | Effect |
| --- | --- |
| `-show_entries SECTION=FIELDS` | Selects packet, stream, chapter, format or error fields, including `stream_tags`, `chapter_tags`, `format_tags` and `stream_disposition`. |
| `-select_streams SPEC` | Selects an absolute stream index, all video (`v`), all audio (`a`) or a type-relative index such as `a:1`. |
| `-count_packets` | Populates `nb_read_packets`. |
| `-show_data` | Prints packet payloads and codec-private bytes in hex and ASCII. |
| `-show_optional_fields MODE` | Chooses `auto`, `never` or `always`. |
| `-of default` | Bracketed sections, with optional `nokey` or `noprint_wrappers`. |
| `-of json` or `-of xml` | JSON defaults to indentation (`json=c=1` for compact records). XML can qualify document names (`xml=q=1`) or produce schema-strict output (`xml=x=1`). |
| `-of compact` or `-of csv` | Delimited rows with separator, field-name, section-name and escape options. |
| `-of flat` or `-of ini` | Qualified keys or grouped sections. Both accept `h=0` to omit array names. Flat accepts a one-byte separator such as `flat=s=/`. |

Surface parses the options and renders text, including invalid UTF-8 metadata and packet hex dumps. [Option parser](options.vive) · [Text rendering](text.vive) · [Section formatting](formatter.vive)

## Supported records and containers

The reader supports Matroska with MPEG-4 Part 2, AVC, PCM S16LE or FLAC, WAVE with integer PCM or G.711, and PCM AIFF or AIFF-C.

| Section | Fields covered |
| --- | --- |
| Packets | Stream index, media type, PTS, DTS and duration in native ticks and seconds, file position, encoded size, parsed key flag and optional payload. Matroska timestamps can differ from decode order for B-pictures. AVC buffers presentation timestamps according to the SPS reorder depth. FLAC packets derive their duration from each compressed frame’s block size. |
| Streams | Codec names and tags, checked MPEG-4 and AVC profile/level and dimensions, picture reordering, supported PCM sample format and depth, channels and known speaker layouts, time base, observed start and duration, packet count, codec-private bytes (including the 34-byte FLAC STREAMINFO), dispositions, and stream tags. A declared Matroska DefaultDuration supplies its reduced average frame rate. |
| Chapters | ID, rational time base, start/end in native ticks and seconds, title and other recognized tags. Matroska reads edition chapters from the header and follows indexed sections for seekable files. WAVE reads cue points and associated `labl` titles, including after data on seekable files. |
| Format | Input name, format names, stream/program/group counts, timing and bitrate when available, size for seekable inputs, probe score and container tags. WAVE file/pipe selection follows the checked RIFF/RIFX/RF64/BW64 reader. |

Timing fields can be absent. For example, unseekable WAVE with no declared sample count may have no duration. The MPEG-4 path reads sequence/VOL and one VOP per packet. The AVC path reads one SPS and PPS from the decoder configuration. It checks length-prefixed access units against that configuration and reads cropped dimensions from the sequence header. Constrained Baseline, High and High 10 streams are covered. For profiles that permit B slices, the current parser requires a VUI reorder bound. Changed in-band SPS/PPS and nonzero CodecDelay are outside the admitted profile. Pixel format, color and transform fields, decoded frame records, frame rates inferred from variable packet spacing, program records, packet skip side data, attachments, WAVE ID3 chapters, and nested or language-qualified Matroska tags are outside this slice. WAVE INFO tags are read before data.

AIFF uses its checked FORM, chunk, COMM, SSND, layout and PCM packet readers. It reports the COMM frame count as the stream duration and exposes the physical PCM independently. That matters for zero-count headers, open-ended FORM or SSND sizes, and a final fractional sample. Files can seek back to sound that precedes COMM and can read text or channel layouts after sound. A pipe requires COMM first and finishes header discovery at SSND. The regular stock AIFF mux writes a zero FORM length on nonseekable output, which neither probe admits as a valid AIFF file. Vive’s explicit finite-pipe writer emits the same usable bytes as seekable stock output. The supported AIFF encodings are signed 8/16/24/32-bit big-endian PCM, signed 16-bit little-endian, unsigned 8-bit, and big-endian float32/float64. [Checked AIFF reader](../aiff/README.md)

For container admission and packet behavior, see the [Matroska reader](../matroska/README.md), [WAVE reader](../wave/README.md), and [AIFF reader](../aiff/README.md).

## Independent checks

The differential uses a [pinned stock FFmpeg build](../upstream/media.md) with `--profile builtin --mode stock` to generate fixtures and reference reports. Use the same shell as the standalone build above.

```sh
STOCK="$PWD/.research-cache/ffmpeg/vive-media-builtin/stock"
python3 ports/ffmpeg/probe/check.py --writers --codecs --sections --hierarchy --app "$WORK/probe/vive-ffprobe" \
  --stock "$STOCK" --work "$WORK/probe-fixtures" --report "$WORK/probe.json"
python3 ports/ffmpeg/probe/build.py --out "$WORK/probe-sanitized" --sanitize
python3 ports/ffmpeg/probe/check.py --writers --codecs --sections --hierarchy --app "$WORK/probe-sanitized/vive-ffprobe" \
  --stock "$STOCK" --work "$WORK/probe-fixtures-sanitized" --report "$WORK/probe-sanitized.json"
```

The release and sanitizer checks each matched 396 file/pipe projections across 22 fixtures and 425 packets per transport. A separate 2^42-tick input matched stock’s microsecond start and duration. The writer suite adds 1,050 byte-for-byte text output comparisons per build across five of these inputs. [JSON results](results.json) · [Text results](writer-results.json)

The AVC/FLAC suite extends that evidence to 28 files. Each build matched 516 JSON comparisons, the 1,050 text comparisons and 706 individual packets on each transport. It covers a cropped SPS, stream-order B pictures, three AVC profiles, genuine FLAC frame durations and 34-byte decoder initialization. [Codec results](codec-results.json)

Each build matched stock on 480 chapter comparisons across 12 fixtures and 72 error comparisons, using all four writers and both file and pipe inputs. It exercises a late Matroska SeekHead target, unindexed chapters, signed IDs and ticks, WAVE cue order, malformed label text, and errors from actual files and pipes. [Section results](section-results.json)

Run `check.py` with `--aiff --aiff-writer "$WORK/aiff/vive-aiff"` to add direct AIFF file and pipe comparisons, including an actual finite mux. The fixture matrix selects complete packet, stream and format records, as well as packet payload bytes. [AIFF probe results](aiff-results.json)

The flat and INI suite adds 1,450 byte-for-byte comparisons per build, including nested sections, empty sections, escaped metadata keys and packet data. [Hierarchical writer results](hierarchy-results.json)

The checker compares complete selected JSON records, including individual packet and codec-private bytes. It separately checks every default field emitted on each fixture, and exercises refusal after successful early packets. The generated binary links no FFmpeg decoder or demuxer. FFmpeg-derived timing code retains its license. [LGPL 2.1](../upstream/licenses/COPYING.LGPLv2.1) · [Pinned FFmpeg sources](../upstream/README.md)
