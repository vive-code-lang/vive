# VVC coded-bitstream units

[units.vive](units.vive) implements the unit reader and writer registered as
`ff_cbs_type_h266`. It selects the syntax for each supported NAL type, retains
VPS, SPS and PPS records, and invalidates dependent PPS records when their SPS
changes. A slice retains the picture, parameter sets and input bytes it needs.
Its payload starts at the bit position left by the slice header. Flush and
close release the cached records, and the slice and SEI finalizers release
their owned references.

The adapter supplies FFmpeg's bitstreams, typed structures, references and
codec syntax routines. The detailed H.266 field grammar remains in
`cbs_h266_syntax_template.c`. The VVCC and Annex B fragment splitter is a
separate provider. FFmpeg's descriptor table states the size and reference
offsets of each native structure.

When an externally owned picture header is written, CBS may promote its
content to a new owner. Surface takes the cached view from the promoted
content and clears it when flushing the owner. FFmpeg 8.1.1 otherwise keeps
the caller's original address and leaves that address in the flushed context.
[The native correction](native-picture-owner.patch) applies the same lifetime
rules to the fallback.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.vvc_cbs.build /tmp/vvc-cbs/link
python3 ports/ffmpeg/h26x/vvc_cbs/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

Enable the VVC parser, decoder, raw demuxer and muxer, `vvc_metadata`,
`trace_headers`, and the VVC FATE framecrc dependencies. The Surface build
adds `--enable-libvive-vvc-cbs`. The checker runs the actual opaque and
decomposed unit paths using single- and multilayer streams, truncated units,
bit-exact metadata edits, reference ownership, and the upstream decoded-frame
references.

The [complete coded-bitstream check](chain.py) combines the NAL splitter,
parser, parameter sets, picture and slice headers, reference lists, filters,
and common CBS services in one FFmpeg. It compares complete VVC metadata
rewrites, decodes both the input and rewritten streams against the upstream
FATE picture references, and round-trips both VVC MP4 sample-entry types
through length-prefixed packets, Annex B and decoded video planes.

```sh
python3 ports/ffmpeg/h26x/vvc_cbs/chain.py "$NATIVE_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

Use the pinned native build with the providers' native corrections and the
same codec, filter and muxer options as the checked build. Include the MP4
muxer, MOV demuxer, rawvideo muxer and `vvc_mp4toannexb`.
