# LCEVC enhancement

The registered decoder postprocessor uses [picture.vive](picture.vive) to
submit enhancement data, lend base and destination planes to the LCEVC SDK,
transfer completed frames and reclaim returned base pictures.
[ownership.vive](ownership.vive) creates and destroys the decoder context,
reads resolution changes and releases the per-frame state. The parser and
postprocessor share the [preset picture sizes](../lcevc_resolution.vive).
The API adapter
projects FFmpeg's frame fields and calls the optional V-Nova decoder library.

The finalizer synchronizes the SDK before collecting returned base handles.
A flush alone can leave a submitted base in flight. Destroying the decoder at
that point loses the cloned FFmpeg frame that the base was holding.
[The native control](native-shutdown.patch) makes the same correction.

Build FFmpeg with `--enable-liblcevc-dec` and the SDK's `lcevc_dec.pc`
available through pkg-config. The checked build also uses
`--enable-libvive-lcevc-runtime`. For unpatched FFmpeg 8.1.1, enabling the
`lcevc_metadata` bitstream filter supplies the coded-bitstream dependency
missing from its minimal decoder configuration.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.lcevc_runtime.build /tmp/lcevc/link
python3 ports/ffmpeg/h26x/lcevc_runtime/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES/lcevc"
```

The checker injects failures into the real SDK call sequence and observes
frame references on each exit. It compares registered frame timing and
geometry with the shipping SDK configuration. A test-only deterministic
dither seed and nonzero input timestamps make decoded pixels comparable
across processes. The SDK uses both a global seed and a per-slice seed derived
from the picture timestamp.

The dual-track MPEG-TS samples expose separate base and enhancement streams.
Selecting the base alone decodes the smaller picture. [The stream-group
client](dual_group.c) matches each enhancement packet to its base timestamp,
passes it through FFmpeg's packet side-data API, and compares the enhanced
output planes. The integrated path and client both use the installed SDK.
