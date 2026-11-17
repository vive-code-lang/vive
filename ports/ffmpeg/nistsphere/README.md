# NIST SPHERE demuxing

The registered probe recognizes `NIST_1A`. Surface reads the declared header extent, interprets each numeric or string field, appends metadata, selects PCM, A-law, µ-law or embedded Shorten, and skips the padding before the first packet. The shared PCM reader supplies packet sizes and seeks. The C adapter supplies AVIO lines, stream storage and the libavformat error and codec identifiers. [Line grammar](header.vive) · [Reader and state transitions](reader.vive) · [Shared PCM operations](../pcm/format/README.md)

Select `--enable-libvive-nistsphere` in the combined build. Run the registered tests with a configured default FFmpeg 8.1.1 build and its FATE sample directory.

```sh
python3 ports/ffmpeg/nistsphere/check.py /path/to/stock /path/to/fate-suite
```

The suite compares packet payloads, metadata, decoded samples, seeks and custom short-reading AVIO contexts for files and pipes. The original upstream FATE target is `fate-nistsphere-demux`. Its µ-law packet payload has CRC `0xc4faddaf`. Add `--vendor /path/to/sph2pipe` to compare the seven LDC speech originals with the compiled reference. Five have matching PCM and two embedded µ-law Shorten encodings have no FFmpeg decoder selected by this demuxer. [LDC speech suite](https://github.com/robd003/sph2pipe/tree/4488d68d6761f02659bc56e90d3635773255f8a6/test)

FFmpeg's original Shorten-marker allocation tests success backwards. On success it leaves the marker byte uninitialized, and on allocation failure it writes through a null pointer. The Surface registration initializes the one-byte marker on success and reports `ENOMEM` on failure. Its metadata append follows FFmpeg's best-effort behavior and preserves earlier tags if an allocation fails. [Native adapter](vive_nistsphere_adapter.h) · [Allocation checks](check.py)

The retained NIST provider and its public fixtures were authored by Mogball. The FFmpeg-derived code retains its upstream LGPL terms.
