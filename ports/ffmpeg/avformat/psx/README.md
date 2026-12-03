# PlayStation audio demuxers

ADS, SVAG, SVS, VAG, VPK and XVAG use the registered FFmpeg 8.1.1 demuxer interface. [probe.vive](probe.vive) identifies the wire formats. [demux.vive](demux.vive) reads their headers, selects the audio codec, builds packets and implements VPK seeking. The native bindings give Surface access to FFmpeg streams, packets and AVIO. The upstream audio decoders consume the resulting packets.

The port handles planar PCM in ADS, MP3 in XVAG, both XVAG byte orders, VAG's interleaved 4 KiB headers, short final SVS packets and per-channel padding in the last VPK block.

The [registered build](../../upstream/media.md) enables the package with `--enable-libvive-psx-demux`.

Use the [paired build paths](../../libraries.md#choose-the-build) and run from the Vive root.

```sh
python3 ports/ffmpeg/avformat/psx/check.py --stock "$STOCK" --vive "$CHECKED"
```

The check compares `ffprobe` metadata and packet hashes, `ffmpeg` PCM output, diagnostics and exit codes on files and pipes. A client calls the registered callbacks directly to compare short probe scores, read errors, stream allocation refusal and VPK packet and seek results. Its inputs are generated locally. FFmpeg’s pinned FATE suite has no target for these six demuxers.
