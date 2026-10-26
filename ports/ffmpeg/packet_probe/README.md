# vive-ffprobe packet listing

`vive-ffprobe` lists packets from a local file or stdin as JSON. The checked Vive program calls libavformat once per packet, selects rows by stream index, stops at a packet limit, and releases the packet and input. The executable links directly to the configured FFmpeg libraries.

Run these commands from the repository root with an existing pinned FFmpeg 8.1.1 build.

```sh
python3 ports/ffmpeg/packet_probe/build.py
ports/ffmpeg/packet_probe/build/vive-ffprobe -show_packets -of json input.mp4
ports/ffmpeg/packet_probe/build/vive-ffprobe -show_packets -of json \
    -select_streams 1 -read_intervals '%+#3' -i input.mp4
cat input.flac | ports/ffmpeg/packet_probe/build/vive-ffprobe -show_packets -of json -
```

The default library directory is `.research-cache/ffmpeg/vive-media-builtin/vive`. Pass `--ffmpeg-build` to use another configured FFmpeg 8.1.1 build, including the stock control. Pass `--native-c` to choose a Core compiler. The build grants foreign authority only to [demux.vive](demux.vive).

## Packet profile

The CLI accepts `-show_packets -of json`, one input path (optionally after `-i`), `-v error`, `-select_streams N` for an absolute decimal stream index, and `-read_intervals '%+#N'` for the first N matching packets. A limit of zero opens and inspects the input but does not allocate or read a packet. `-` and `pipe:0` select stdin. File and pipe are the allowed protocols. Demuxer availability comes from the linked FFmpeg build.

Each row reports `stream_index`, `pts`, `dts`, `duration`, `size` and `flags` in demux order, using FFmpeg's stream time units. Unknown timestamps and zero durations are omitted. Size is a decimal JSON string, matching ffprobe. The flags encode key, discard and corrupt. An empty valid stream produces `{"packets":[]}`. An input that cannot be opened produces `{}` and a failing exit status. A later read or write failure returns a failing status after releasing the input. Already written rows remain visible when stdout is writable.

This fixed projection excludes packet payloads, tags, side data, packet position, timestamp-to-seconds conversions, stream/frame listings, media-type stream specifiers and time-based seeking. It reports metadata for every demuxed stream unless a numeric stream filter is supplied.

## Native custody

[probe.vive](probe.vive) owns the iteration and all stop paths. [demux.vive](demux.vive) privately wraps an `AVFormatContext *` in `Demux` and an `AVPacket *` in `EmptyPacket`. A successful read transfers the empty slot into a filled `Packet`. Metadata projection consumes the packet and returns six plain words. EOF and read errors return the empty slot to the caller, which frees it before closing the session. Closing consumes its resource on either result, including a reported failure. A populated packet is released before filtering or writing its scalar row.

[host.c](host.c) handles argv, libavformat open/discovery, one `av_read_frame` operation, packet fields, the matching FFmpeg destructors, and JSON serialization. The host chooses the input once per CLI invocation. The public Vive entry accepts only a numeric stream index and packet limit. Native pointers are words inside the explicitly trusted module, never public inputs or row fields. The C adapter and FFmpeg remain trusted for pointer lifetimes and synchronous return without foreign unwinding.

Two language boundaries are visible in this port. The foreign ABI represents a native handle as a word, so the defining module has to establish its pointer type, provenance and destructor manually. A foreign call has two ordinary outcomes, while demux has three. The module returns a reason word on its non-packet edge to distinguish EOF from error. Opaque resource types prevent unsafe disposal, but the caller still spells out cleanup along each edge.

## Qualification

```sh
python3 ports/ffmpeg/packet_probe/check.py
python3 ports/ffmpeg/packet_probe/check.py --sanitize
```

The checker builds the production and instrumented binaries from the same sources. It compares the six-field decoded JSON projection with pinned stock ffprobe on an interleaved MPEG-4/AAC MP4 with reordered and negative timestamps, FLAC, timestamp-less Annex B H.264, a valid empty WAVE, invalid inputs, stdin, filters and early stops. The stock oracle ignores side data outside this profile. Test-only instrumentation follows actual handle addresses through acquisition, read, EOF and destruction. It injects failures at open, discovery, allocation, read, projection, output and destruction. Closing stdout before the first row exercises a real OS write error. The compiler rejects double consumption, implicit disposal, forged packets and export from an unauthorized module.

[Results](results.json) retain packet records, acquisition/destruction counts per case and the library build receipt. Sanitizer flags cover generated Vive and the host adapter. The linked FFmpeg archives use their existing build flags. This implementation allocates one native packet object per attempted read; the upstream ffprobe loop reuses an object. No throughput comparison was run.
