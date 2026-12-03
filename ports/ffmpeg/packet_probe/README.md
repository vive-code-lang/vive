# vive-ffprobe packet listing

`vive-ffprobe` lists packets from a local file or stdin as JSON. The checked Vive program calls libavformat once per packet, selects rows by stream index, stops at a packet limit, and releases the packet and input. The executable links directly to the configured FFmpeg libraries.

Use this program to list packet metadata for a format enabled in an FFmpeg 8.1.1 library build. For stream, chapter or format reports, [choose a different probe](../probe/README.md).

## List one packet

Prepare the [pinned stock libraries](../transcode/README.md#build-a-linked-client) and the [100 ms mono WAVE fixture](../probe/README.md#standalone-vive-ffprobe). Keep `WORK` set to the fixture directory, then run the following from the repository root. The packet-listing and standalone probes live in separate output directories.

```sh
STOCK="$PWD/.research-cache/ffmpeg/vive-media-builtin/stock"
python3 ports/ffmpeg/packet_probe/build.py --ffmpeg-build "$STOCK" --output "$WORK/packet/vive-ffprobe"
"$WORK/packet/vive-ffprobe" -show_packets -of json -read_intervals '%+#1' "$WORK/silence.wav"
```

The first packet starts at tick 0. It holds 512 samples (1,024 bytes). The `packets` array contains a single row.

```json
{"stream_index":0,"pts":0,"dts":0,"duration":512,"size":"1024","flags":"K__"}
```

Pass `--ffmpeg-build` the `vive` library directory to exercise a [paired build](../upstream/media.md#build-and-compare). The default path is `.research-cache/ffmpeg/vive-media-builtin/vive`. The build grants foreign authority to [demux.vive](demux.vive).

## Packet profile

The CLI accepts `-show_packets -of json`, one input path (optionally after `-i`), `-v error`, `-select_streams N` for an absolute decimal stream index, and `-read_intervals '%+#N'` for the first N matching packets. A limit of zero opens and inspects the input but does not allocate or read a packet. `-` and `pipe:0` select stdin. File and pipe are the allowed protocols. Demuxer availability comes from the linked FFmpeg build.

Each row reports `stream_index`, `pts`, `dts`, `duration`, `size` and `flags` in demux order, using FFmpeg's stream time units. Unknown timestamps and zero durations are omitted. Size is a decimal JSON string, matching ffprobe. The flags encode key, discard and corrupt. An empty valid stream produces `{"packets":[]}`. An input that cannot be opened produces `{}` and a failing exit status. A later read or write failure returns a failing status after releasing the input. Already written rows remain visible when stdout is writable.

This fixed projection excludes packet payloads, tags, side data, packet position, timestamp-to-seconds conversions, stream/frame listings, media-type stream specifiers and time-based seeking. It reports metadata for every demuxed stream unless a numeric stream filter is supplied.

## Native custody

[probe.vive](probe.vive) owns the iteration and all stop paths. [demux.vive](demux.vive) privately wraps an `AVFormatContext *` in `Demux`. Each nonzero-limit scan allocates a single `AVPacket *` as `EmptyPacket`. A successful read transfers that shell into a filled `Packet`. Metadata projection consumes the packet, unreferences its FFmpeg buffers, and transfers the same shell back as `EmptyPacket` on both ordinary outcomes. Six plain words make up the successful row. Filtering and JSON output happen after payload release.

The last selected row, EOF or a read error leaves the caller with an empty shell to free before closing the session. Metadata or output errors take the same cleanup route. A destructor that reports an error has already consumed its resource and cannot be called again. A zero packet limit opens and inspects the input without allocating a shell.

[host.c](host.c) handles argv, libavformat open/discovery, one `av_read_frame` operation, packet fields, the matching FFmpeg destructors, and JSON serialization. The host chooses the input once per CLI invocation. The public Vive entry accepts only a numeric stream index and packet limit. Native pointers are words inside the explicitly trusted module, never public inputs or row fields. The C adapter and FFmpeg remain trusted for pointer lifetimes and synchronous return without foreign unwinding.

Two language boundaries are visible in this port. The foreign ABI represents a native handle as a word, so the defining module has to establish its pointer type, provenance and destructor manually. A foreign call has two ordinary outcomes, while demux has three. The module returns a reason word on its non-packet edge to distinguish EOF from error. Opaque resource types prevent unsafe disposal, but the caller still spells out cleanup along each edge.

## Qualification

```sh
python3 ports/ffmpeg/packet_probe/check.py --ffmpeg-build "$STOCK" --stock-build "$STOCK" --report "$WORK/packets.json"
python3 ports/ffmpeg/packet_probe/check.py --ffmpeg-build "$STOCK" --stock-build "$STOCK" --sanitize --report "$WORK/packets-san.json"
```

The checker builds the production and instrumented binaries from the same sources. It compares the six-field decoded JSON projection with pinned stock ffprobe on an interleaved MPEG-4/AAC MP4 with reordered and negative timestamps, FLAC, timestamp-less Annex B H.264, a valid empty WAVE, invalid inputs, stdin, filters and early stops. The stock oracle ignores side data outside this profile. Test instrumentation tracks each native handle, holds a temporary reference to the real packet data, and verifies that the reference count falls during payload release. The shell must be physically empty before reading or freeing it. It injects failures at open, discovery, allocation, read, projection, payload release, output and destruction. Closing stdout before the first row exercises a real OS write error. The compiler rejects double consumption, a missing shell release, implicit disposal, forged packets and export from an unauthorized module.

[Results](results.json) retain packet records, acquisition/destruction counts per case and the library build receipt. Sanitizer flags cover generated Vive and the host adapter. The linked FFmpeg archives use their existing build flags. The [3968d9f baseline receipt](results-3968d9f.json) recorded 16 shell allocations for the 15-packet MP4. The current scan allocates one shell and releases all 15 packet payloads.

## Packet-shell comparison

[Raw timings and call counts](benchmark.json) compare the published `3968d9f` CLI, the reusable-shell CLI and pinned FFmpeg 8.1.1 stock ffprobe on one Apple M5 Max. The two Vive binaries use the same `0c153df` Core compiler, `-O2` host compilation and stock FFmpeg archives. Stock uses the original executable with compact JSON. Each scan produced identical decoded JSON for the six fields. Stock's writer emitted more bytes.

| Scan | Rows emitted | Shells, baseline → reuse | Stock ms | Baseline ms | Reuse ms | Paired reuse / baseline, median [IQR] |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| FLAC | 32,768 | 32,769 → 1 | 92.61 | 52.70 | 52.86 | 0.983 [0.944, 1.044] |
| Matroska, all streams | 36,045 | 36,046 → 1 | 95.94 | 50.82 | 50.36 | 0.988 [0.948, 1.006] |
| Matroska, audio only | 32,768 | 36,046 → 1 | 88.66 | 51.08 | 50.05 | 0.974 [0.945, 0.991] |

The time columns are individual medians. The last column pairs times within a block before computing the median and quartiles. Reuse removed the per-read shell allocations. The middle half of paired ratios crossed parity on both full scans. On the selected scan, stock marked the video stream for discard in libavformat, so it received 32,770 packets from successful reads. Both Vive versions read all 36,045 packets and selected the same 32,768 audio rows themselves.

Each measurement starts immediately before process launch and ends after exit, with warm filesystem caches and stdout redirected to the null device. It includes discovery, demux, JSON formatting, writes and cleanup. Each program had one warmup per case and twelve measured blocks with balanced execution order. Separate instrumented executables counted only packet calls originating in each CLI. Stock allocated one shell and explicitly called unref on the blank EOF shell after releasing every populated packet. The full stock timing includes its general CLI and different writer. These process timings do not isolate allocator latency.

To repeat the comparison, run the preparation and measurement phases separately. Preparation generates the FLAC and interleaved MPEG-4/FLAC Matroska inputs, rebuilds the baseline sources from Git and validates packet records and native caller allocations. The timed phase uses the uninstrumented executables.

```sh
python3 ports/ffmpeg/packet_probe/benchmark.py prepare --work /tmp/vive-packet-comparison
python3 ports/ffmpeg/packet_probe/benchmark.py measure --work /tmp/vive-packet-comparison \
    --blocks 12 --report /tmp/vive-packet-comparison/results.json
```
