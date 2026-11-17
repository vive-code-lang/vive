# Adaptive streaming checkpoint

Seven checked providers were exercised through FFmpeg 8.1.1 on Apple M5 Max
and Intel Xeon Platinum 8573C. The receipt records each host's observations
and process status. [Qualification data](qualification.json)

| Upstream source | Checked work | Remaining native work |
| --- | --- | --- |
| `dash.c` | Complete filename template parsing, substitution and formatting | Malformed-format diagnostic |
| `hlsplaylist.c` | All eight master and media playlist writers | AVIO, scalar formatting, calendar conversion and log calls |
| `hls.c` | Tag, attribute, key and byte-range parsing, segment record assembly, sequence masking and reload timestamp adjustment | Protocol lifecycle, rendition and playlist constructors, extension validation, stream selection, segment reads, seeking, ID3 handling and packet delivery |
| `dashdec.c` | SegmentTimeline field conversion, time and sequence lookup, current/minimum/maximum sequence calculations | Parsing the enclosing XML hierarchy, representation and fragment ownership, live refresh, HTTP/AVIO, seeking and packet delivery |
| `dashenc.c` | SegmentTemplate, SegmentTimeline, SegmentList, BaseURL, window starts and duration output | Adaptation sets, full manifest envelope, packet segmentation, fragment and filesystem lifecycle |
| `hlsenc.c` | Append-mode playlist restoration, program-date and sequence state, filename templates and relative master links | Allocation and retention of segments, sliding windows, stream maps, HLS packet cuts, encryption and file lifecycle |
| `segment.c` | Reference stream selection, time/frame schedules, packet split decisions and timestamp updates, list row formatting | Child muxer creation, segment open/close, header/trailer lifecycle and I/O |

The HLS input check used seven valid playlists over files and loopback HTTP
and six malformed local manifests. Each host matched 792 public packet
observations including seeks. DASH input used original builds with libxml2
enabled. Its single-file range case compares four packets because the stock
full-client read or seek run timed out. The remaining valid DASH cases
compared full packet listings and seeks. The segment mux API client remuxed
MPEG-2 video with B frames and MP2 audio. The format-specific READMEs give
fixture and coverage details.

The unfinished SAMPLE-AES draft in `hls_sample/sample.vive` has no registered
provider or ABI adapter. Its first export stopped at the multiple-result return
in `hls_sample_packet`. Continue by binding the outputs of `video` explicitly,
exporting the setup, stream and packet procedures, then comparing all three
original entry points with stock before integrating them. SAMPLE-AES remains
native in ordinary FFmpeg. The AES-128 HLS test used full-segment encryption.
