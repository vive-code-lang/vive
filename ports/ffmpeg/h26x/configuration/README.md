# AVC-family configuration records

[records.vive](records.vive) reads the AVC, HEVC and VVC decoder configuration
records used by FFmpeg's coded-bitstream framework. It reads the parameter-set
arrays, including the optional VVC profile/tier/level record, and remembers the
length-prefix width for later packets. The three formats and LCEVC use the
same [NAL-array reader](ranges.vive). The native interface passes each completed
array to the packet splitter and retains the resulting units in the fragment.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.configuration.build /tmp/h26x-config/link
python3 ports/ffmpeg/h26x/configuration/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

Enable the three raw demuxers, muxers, parsers, decoders and metadata filters,
the rawvideo encoder and framecrc in both builds. The Surface build also uses
`--enable-libvive-h26x-configuration`. The checker constructs configuration
records from real conformance streams, truncates or corrupts the records,
then feeds subsequent packets to the same context. It checks the decoded
length width, partial NAL arrays, diagnostics, byte ownership, rewritten
streams and upstream frame references.
