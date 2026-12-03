# Adaptive streaming in FFmpeg

When playlist or segment output changes, identify the FFmpeg routine responsible for that field. For example, the DASH template writer expands `$Number$` in a filename, while the segment muxer decides when to start a new file. Use the [paired build](../../libraries.md#choose-the-build) with the corresponding muxer or demuxer enabled. DASH input needs libxml2.

| Upstream source | Checked work | Remaining native work |
| --- | --- | --- |
| [`dash.c`](dash_template/README.md) | Complete filename template parsing, substitution and formatting | Malformed-format diagnostic |
| [`hlsplaylist.c`](hls_playlist/README.md) | All eight master and media playlist writers | AVIO, scalar formatting, calendar conversion and log calls |
| [`hls.c`](hls_manifest/README.md) | Tag, attribute, key and byte-range parsing, segment record assembly, sequence masking and reload timestamp adjustment | Protocol lifecycle, rendition and playlist constructors, extension validation, stream selection, segment reads, seeking, ID3 handling and packet delivery |
| [`dashdec.c`](dash_timeline/README.md) | SegmentTimeline field conversion, time and sequence lookup, current/minimum/maximum sequence calculations | Parsing the enclosing XML hierarchy, representation and fragment ownership, live refresh, HTTP/AVIO, seeking and packet delivery |
| [`dashenc.c`](dash_segments/README.md) | SegmentTemplate, SegmentTimeline, SegmentList, BaseURL, window starts and duration output | Adaptation sets, full manifest envelope, packet segmentation, fragment and filesystem lifecycle |
| [`hlsenc.c`](hls_append/README.md) | Append-mode playlist restoration, program-date and sequence state, filename templates and relative master links | Allocation and retention of segments, sliding windows, stream maps, HLS packet cuts, encryption and file lifecycle |
| [`segment.c`](segment_mux/README.md) | Reference stream selection, time/frame schedules, packet split decisions and timestamp updates, list row formatting | Child muxer creation, segment open/close, header/trailer lifecycle and I/O |
| [`hls_sample_encryption.c`](hls_sample/ffmpeg.patch) | Audio setup metadata, H.264 NAL scanning and compaction, and selection of encrypted audio and video spans | Codec header parsing, AES primitives, stream layout and packet storage |

## Compare SAMPLE-AES packet handling

FFmpeg calls the [SAMPLE-AES worker](hls_sample/sample.vive) after it has obtained the media packet. The [adapter](hls_sample/hls_sample_adapter.h) passes the packet bytes to the worker, which selects whole cipher blocks for the host to decrypt. The [provider](../../upstream/packages/hls_sample.py) exports setup, stream and packet operations. The [C client](hls_sample/probe.c) calls all three, observing setup fields, status, packet size, bytes, padding and the initialization vector.

Use a paired build with HLS input enabled in both binaries and `--enable-libvive-hls-sample` on the candidate. From the Vive root, pass the two build directories to this probe. It links one client to each build and compares the resulting traces.

```sh
python3 - "$STOCK" "$CHECKED" <<'PYTHON'
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, "ports/ffmpeg")
from upstream.registered_client import cached_client

source = Path("ports/ffmpeg/avformat/adaptive/hls_sample/probe.c")
stock, candidate = (cached_client(Path(build), source) for build in sys.argv[1:])
expected = subprocess.check_output([stock])
actual = subprocess.check_output([candidate])
if expected != actual:
    raise SystemExit("SAMPLE-AES traces differ")
print(f"Matched {len(actual)} trace bytes")
PYTHON
```

The probe generates setup records and H.264, AAC, AC-3 and E-AC-3 packets in memory. A matching trace covers calls to these helpers. For playlist loading, segment delivery and seeking, follow the [HLS manifest guide](hls_manifest/README.md).

## Adaptive streaming checkpoint

The [FFmpeg 8.1.1 receipt](qualification.json) records the first seven rows above on Apple M5 Max and Intel Xeon Platinum 8573C, including process exit codes. Its encrypted HLS case used whole-segment AES-128. The SAMPLE-AES probe above exercises encryption within individual packets separately.

The HLS input check used seven valid playlists over files and loopback HTTP
and six malformed local manifests. Each host matched 792 public packet
observations including seeks. DASH input used original builds with libxml2
enabled. Its single-file range case compares four packets because the stock
full-client read or seek run timed out. The remaining valid DASH cases
compared full packet listings and seeks. The segment mux API client remuxed
MPEG-2 video with B frames and MP2 audio. The format-specific READMEs give
fixture and coverage details.
