# Registered MP3 demux, MOV audio index and FFprobe option writes

These receivers call FFmpeg 8.1.1 through its registered input formats and command-line programs. Prepare the products once on Linux with Git, a C compiler, binutils, Make, Lean 4.19.0 and libmp3lame. Set `FFMPEG` to the unpacked FFmpeg 8.1.1 source at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`, or replace `--ffmpeg-source "$FFMPEG"` with `--archive /path/to/n8.1.1.tar.gz`. `--stock-build` accepts an existing matching static SDK. The MP3 and MOV receivers can share the stock build.

```sh
CACHE=/tmp/vive-registered-formats
SOURCES=$CACHE/format-sources
DRIVER=benchmarks/studies/ffmpeg/demux_history/prepare.py

for profile in ffprobe-options mp3-demux mov-index; do
    python3 "$DRIVER" stage "$profile" --sources "$SOURCES"
    python3 "$DRIVER" compiler "$profile" --sources "$SOURCES"
done
python3 "$DRIVER" build ffprobe-options --sources "$SOURCES" --cache "$CACHE" \
    --native-c "$SOURCES/issuer-options/core/.lake/build/bin/nativeC" --ffmpeg-source "$FFMPEG"
python3 "$DRIVER" build mp3-demux --sources "$SOURCES" --cache "$CACHE" \
    --native-c "$SOURCES/h264-external-compiler/core/.lake/build/bin/nativeC" --ffmpeg-source "$FFMPEG" --cc gcc
python3 "$DRIVER" build mov-index --sources "$SOURCES" --cache "$CACHE" \
    --native-c "$SOURCES/issuer-mov/core/.lake/build/bin/nativeC" --ffmpeg-source "$FFMPEG"

./benchmarks/bench study ffmpeg-command-ffprobe-options --cache "$CACHE" --sources "$SOURCES"
for boundary in crc seek packet content; do
    ./benchmarks/bench study "ffmpeg-mp3-demux-$boundary" --cache "$CACHE"
done
./benchmarks/bench study ffmpeg-mov-audio-index --cache "$CACHE"
./benchmarks/bench study ffmpeg-mov-audio-index --cache "$CACHE" --original
```

`--rounds 0` qualifies the outputs. `--cpu N` pins a run. MP3 downloads the complete FATE `gapless.mp3`, `compl.bit` and `he_44khz.bit` recordings and the minimp3 `l3-test45.bit` vector to the cache. `--media-dir` can supply these files offline. The original LAME 3.100 fixture code generates the two complete ReplayGain-tagged Xing and Info controls. It uses the same PCM, encoder parameters and returned tag bytes as `64e5a9889:ports/ffmpeg/mpaudio/{reference.py,demux/metadata_fixtures.py}`.

## Measured boundaries

| Study | Timed operation | Independent output check |
| --- | --- | --- |
| `ffmpeg-command-ffprobe-options` | The original complete FFprobe command replaces its output format from the same file one or 64 times. The timed input is a 4,096-sample stereo WAV. | Stock and checked commands produce identical size JSON. The original clock launches four processes per arm and block. |
| `ffmpeg-mp3-demux-crc` | The original client times FFmpeg's CPU-dispatched CRC-16/ANSI, the prior checked CRC and the selected checked four-byte update. A second run evaluates the two-table byte control. The receiver also times registered opens and complete fixed/float decodes. | All 16 alignments and seeds at 16 lengths pass on both original files. For each physical AVIO checksum call, all four arms match its length, seed and full residue. Metadata and all decoded bytes agree. |
| `ffmpeg-mp3-demux-seek` | The original five-format client times open or warm `av_seek_frame` at six original targets through TOC, fast and generic routes. The following read and packet-position checks sit outside the seek clock. | Stock, prior, tags, single-candidate and selected registrations agree on packet positions. Four separately linked programs also return identical full linear and post-seek PCM. |
| `ffmpeg-mp3-demux-packet` | The original client drains to EOF through the demuxer's direct callback, public raw reads and public parsed reads. A separate full command switches between the previous and selected reader in one FFmpeg image. | Complete FFprobe packet JSON, including all compressed payload bytes, and complete fixed/float decoded PCM match stock. |
| `ffmpeg-mp3-demux-content` | The original same-executable client times stock and checked `read_probe` on six physical prefixes. Complete file and pipe decodes select either callback in the same FFmpeg image. | Eighteen raw/public score and chosen-format results agree. The automatic jobs observe the chosen callback. The forced-format controls bypass it and return the same complete PCM. |
| `ffmpeg-mov-audio-index` | The original process CPU timer opens a real MOV, builds its index and optionally calls `av_read_frame` through EOF. Stock, checked per-chunk and checked per-packet registrations share the same FFmpeg libraries. | All packet timestamps, positions, durations, flags and payload bytes match the generated original PCM. The two-second default has 94 packets and 384,000 bytes. `--original` selects 300 seconds, 14,063 packets, 57,600,000 bytes, 64 opens or four complete reads and 18 paired blocks. |

The MP3 whole commands share stock fixed and floating audio decoders. They isolate the registered demux changes. The historical whole-application measurements also included the larger checked decoder. The retained two-nibble byte CRC is a reconstruction of the documented intermediate algorithm, using the corresponding two rows of the published polynomial table. The prior nibble, selected four-byte, and FFmpeg CRC bodies come from the original sources.

## Source and measurements

The historical study revisions remain provenance labels. The loaders obtain source from public Git plus the text differences in `sources/`. The original benchmark clients and the two registered MP3 translation units are retained at their original paths. Every seek source has its own FFInputFormat and checked helper symbols. The single-candidate role comes from the original `seek_single_reference.patch` applied to `64e1f894`. The complete revision and file inventory is in [profiles.json](sources/profiles.json).

- FFprobe uses the original `12e9a7a56` timer and the implementation at `6333024fb`, with Core issuer `e7c2ebc45`. The 24-block Xeon receipt contains 384 measured child launches. [Retained timing](ffprobe-options-xeon.json.gz)
- MP3 uses the original `64e5a9889` demux snapshots and `84cc41f3d` content study with the shared recovered `c76fe1936` issuer and runtime. The Xeon run used GCC 13 for the checked exports and one Clang 18 FFmpeg 8.1.1 SDK for all libraries and registered host units. Each boundary has six paired blocks. [CRC](mp3-crc-xeon.json.gz) · [Seek](mp3-seek-xeon.json.gz) · [Packet reads](mp3-packet-xeon.json.gz) · [Content](mp3-content-xeon.json.gz)
- MOV uses the registered sources at `d748bb918` and the observation retained at `84cc41f3d:ports/ffmpeg/mov/registered/audio-index-linux.json`. Public revision `80025b367` contains the same compiled Lean issuer inputs, declared structural-keys input and native runtime as historical `4014c3e5b`. The exact per-packet control comes from the original MOV host patch. [Two-second timing](mov-index-quick-xeon.json.gz) · [Original five-minute timing](mov-index-original-xeon.json.gz)

Original Vive receiver code uses Apache-2.0 WITH LLVM-exception. FFmpeg source, derived registered code and MP3 checksum implementations keep their original LGPL-2.1-or-later notices. The staged source includes the repository LICENSE, NOTICE and FFmpeg upstream license texts. The external FATE and minimp3 fixtures retain their upstream terms. [FFmpeg upstream license notices](../../../../ports/ffmpeg/upstream/licenses)
