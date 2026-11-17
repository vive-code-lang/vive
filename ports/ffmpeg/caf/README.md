# Apple Core Audio Format

`--enable-libvive-caf` selects the registered CAF demuxer and muxer in FFmpeg 8.1.1. The [format tables](registration.vive) supply their public descriptors and the 35 ordered codec-tag mappings. MOV and CAF share the [classic QuickTime channel layout](../mov/chan), PCM codec lookup and elementary-stream descriptor services.

- The [input header](demux.vive) reads the description, clips the binary64 sample rate, dispatches chunks, and positions the input at the first audio payload. Its [metadata reader](metadata.vive) parses information fields and the AAC, ALAC, FLAC and Opus magic cookies. AVIO calls and public stream updates retain their order on short or malformed input.
- The [packet reader](packets.vive) handles fixed and variable packet sizes, duplicates in an existing stream index, priming and final duration. It uses FFmpeg’s shared index insertion and lookup APIs so CAF seeks obey the same flags as other containers.
- The [writer](mux.vive) admits streams, writes descriptions and cookies, owns the growing packet-table buffer, and patches sizes when a seekable output closes. Fixed-size streams can write directly to a pipe.

Compare a pristine build and a configured candidate from the same upstream release. Use matching codec, demuxer and parser configurations. The compressed file/pipe cases also use the AAC, Opus and FLAC parsers when comparing public packet flags. The four runners exercise different interfaces.

```sh
python3 ports/ffmpeg/caf/check.py STOCK CANDIDATE --out /tmp/caf-media
python3 ports/ffmpeg/caf/mux_check.py STOCK CANDIDATE --out /tmp/caf-mux
python3 ports/ffmpeg/caf/packets_check.py STOCK CANDIDATE --out /tmp/caf-packets
python3 ports/ffmpeg/caf/input_check.py STOCK CANDIDATE --out /tmp/caf-input --samples /path/to/fate-suite
```

The media check authors audio independently, cross-decodes files and pipes, and holds the pipe producer open until the consumer emits a packet. The callback checks inspect native allocator and AVIO failures, public stream fields, partial metadata and index state. Upstream `fate-caf` and `fate-lavf-caf` exercise the original PCM, ALAC, AMR-NB, QDM2, and MACE6 fixtures.
