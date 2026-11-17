# HEVC multilayer video parameter sets

The Surface extension parser reads multilayer and auxiliary VPS syntax for
FFmpeg 8.1.1. It derives layer mappings, views, output sets, picture dimensions,
conformance windows, sample depths and decoded picture buffer sizes. The
parser reports unsupported stream features at the same point as FFmpeg, where
the outer VPS decoder can still use the base layer.

The adapter exposes the common bit reader, profile/tier/level reader, native
VPS fields and FFmpeg's diagnostic sink. The registration option is
`--enable-libvive-hevc-vps-extension`. [Surface parser](extension.vive) ·
[FFmpeg adapter](vps_extension_adapter.h)

Build from the repository root with the pinned 8.1.1 archive. The stock build
can be shared with the HEVC parser checks.

```sh
python3 ports/ffmpeg/h26x/hevc_vps_extension/build.py stock --out "$work" --archive "$archive"
python3 ports/ffmpeg/h26x/hevc_vps_extension/build.py vive --out "$work" --archive "$archive"
python3 ports/ffmpeg/h26x/hevc_vps_extension/check.py "$work/stock" "$work/vive"
make -C "$work/vive" SAMPLES="$samples" fate-hevc-mv-nuh-layer-id
```

The differential exercises byte alignment, truncated buffers, optional PTLs,
multiple scalability types, auxiliary dimensions, independent layers, invalid
dependency tables and stored state on refusal. The FATE check decodes both
views of a stream whose second layer has NAL layer ID 6.
