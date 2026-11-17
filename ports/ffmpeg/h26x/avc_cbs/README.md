# AVC coded-bitstream units

[units.vive](units.vive) selects each AVC NAL syntax, installs sequence and
picture parameter sets, and retains slice payloads at their original byte and
bit offsets. It also supports writing a slice header by itself. [state.vive](state.vive)
implements discard policy and releases parameter-set references on flush and
close. FFmpeg's registration describes the C layouts and the SEI list finalizer.
Each NAL syntax uses the reader and writer selected in the same FFmpeg build.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.avc_cbs.build /tmp/avc-cbs/link
python3 ports/ffmpeg/h26x/avc_cbs/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

Enable the H.264 demuxer, muxer, decoder and parser, `h264_metadata`,
`trace_headers`, the rawvideo encoder and `framecrc` in both builds. Enable
`--enable-libvive-avc-cbs` in the Surface build. The checker compares bit
cursors and diagnostics, partial output and parameter-set state, a refused
slice-buffer allocation, and discard behavior with missing headers. It then
decodes the rewritten AUD, reference-picture and MBAFF conformance streams
against their official FFmpeg FATE frame CRCs.

Run the complete coded-bitstream path in a combined build with MOV input, MP4
and rawvideo output enabled. The checker inspects the registered objects for
all 18 providers, rewrites length-prefixed AVC from two real MP4 files and
compares both the container and the decoded planes. Full mode also rewrites
every upstream AVC conformance stream, decodes each one against its official
frame reference and runs the official AVC CBS bitstream references.

```sh
python3 ports/ffmpeg/h26x/avc_cbs/chain.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES" --all-conformance
```
