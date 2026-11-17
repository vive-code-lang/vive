# VVC decoded-picture buffer

[admission.vive](admission.vive) rejects duplicate picture order counts,
selects the I/P/B picture type from the coded slices, and records recovery,
output and cropping state. [entries.vive](entries.vive) resolves both full
and low-bit picture order counts and maps a sample to its coding tree block.
Reference lookup excludes the current picture, whose low bits can match an older
long-term reference. New-picture admission still detects any duplicate full POC.

[output.vive](output.vive) holds pictures until the sequence's reorder limit
allows output, finds the smallest signed picture order count, and advances
across sequence wrap. It marks pictures for early output when the buffer is
full. FFmpeg retains its typed frame objects, native allocation services and
the reference-counted output frame. A refused output reference still updates
the DPB at the same point as a successful output.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.vvc_dpb.build /tmp/vvc-dpb/link
python3 ports/ffmpeg/h26x/vvc_dpb/check.py "$NATIVE_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

Enable the VVC parser, decoder, demuxer and normal decoded-frame FATE
dependencies in both builds. Add `--enable-libvive-vvc-dpb` and the archive
and header search paths to the Surface build. The direct checker exercises
signed picture order, ties, sequence wrap, grain, corrupt pictures and output
allocation failure. The public decoder check compares metadata with one and
four decoding threads and runs the upstream picture references.
