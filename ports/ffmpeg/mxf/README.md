# Material Exchange Format

The checked providers attach to FFmpeg's registered MXF demuxer and its MXF, D-10 and OP-Atom muxers. Each provider directory has a Surface implementation, an adapter for FFmpeg's structures and AVIO, and a build that checks its registered object uses the selected exports. The common provider owns pixel layouts and content package rates. The reader's KLV provider owns run-in and BER parsing, key probing, and stream/body lookup. The partition provider reads partition and primer packs and applies metadata-set precedence.

Build an individual provider with its `build.py` and the pinned FFmpeg archive. Use `--help` for the archive, compiler, linker and output locations. The project-wide provider build can combine these replacements in one candidate.

Run the registered reader differential against the FFmpeg FATE samples or other MXF files:

```sh
python3 ports/ffmpeg/mxf/check.py STOCK/ffprobe CANDIDATE/ffprobe SAMPLES/mxf
```

It compares the complete stream and format metadata, packet timestamps, flags, and payload hashes, then seeks backwards and forwards on every input. It also changes one field at a time in the first sample to exercise malformed BER, partition offsets and primer packs.
