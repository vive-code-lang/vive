# HEVC multilayer video parameter sets

The Surface extension parser reads multilayer and auxiliary VPS syntax for
FFmpeg 8.1.1. It derives layer mappings, views, output sets, picture dimensions,
conformance windows, sample depths and decoded picture buffer sizes. The
parser reports unsupported stream features at the same point as FFmpeg, where
the outer VPS decoder can still use the base layer.

Surface reads the padded bitstream directly and carries its cursor across the
shared profile/tier/level reader. The adapter exposes native VPS fields and
FFmpeg's diagnostic sink. The registration option is
`--enable-libvive-hevc-vps-extension`. [Surface parser](extension.vive) ·
[FFmpeg adapter](vps_extension_adapter.h)

Build from the repository root with the pinned 8.1.1 archive. The stock build
can be shared with the HEVC parser checks.

```sh
python3 ports/ffmpeg/h26x/hevc_vps_extension/build.py stock --out "$work" --archive "$archive"
python3 ports/ffmpeg/h26x/hevc_vps_extension/build.py vive --out "$work" --archive "$archive"
python3 ports/ffmpeg/h26x/hevc_vps_extension/check.py "$work/stock" "$work/vive"
make -C "$work/vive" -f Makefile -f "$PWD/ports/ffmpeg/h26x/hevc_vps_extension/probe.mk" \
    SAMPLES="$samples" fate-vive-hevc-vps-extension
```

To exercise FFmpeg’s unchecked reader, configure both upstream trees with
`--disable-safe-bitstream-reader` and run the same comparisons on those builds.

The differential exercises byte alignment, truncated buffers, optional PTLs,
multiple scalability types, auxiliary dimensions, independent layers, invalid
dependency tables and stored state on refusal. The nine upstream FATE cases
cover auxiliary alpha, left/right view selection, long-term references, a
secondary layer with NAL layer ID 6, switching view counts midstream, and
four multiview conformance streams.
