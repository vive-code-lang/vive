# CBS metadata filters

The registered `vp9_metadata`, `mpeg2_metadata`, `av1_metadata` and
`apv_metadata` BSFs call the Vive fragment operations when FFmpeg 8.1.1 is
configured with `--enable-libvive-codec-metadata`. FFmpeg keeps ownership of
the packets, codec options, parsed CBS structures and serialization. The
checked code selects units, applies requested fields, inserts or deletes
units, chooses warnings and remembers the MPEG-1 and VP9 warnings already
issued. MPEG-2 uses FFmpeg's existing rational reduction and nearest supported
frame rate calculations.

The separate native registration patch adds the omitted
`apv_metadata_bsf_select="cbs_apv"` dependency. Without it, a minimal FFmpeg
8.1.1 build registers the filter but rejects APV initialization. Selecting the
APV parser also supplies CBS in an unmodified stock build.

`client.c` passes compressed packets through the public AVBSF API. It checks
timestamps, flags, side data, opaque references, EAGAIN and EOF. The Python
driver links the client separately against two static FFmpeg builds, compares
the complete traces and bodies, and checks which inputs produce errors or
change bytes. Cases include color and timing options, individual frames and
multi-unit packets, initial and packet-side extradata, and malformed input
followed by a valid frame.

From the repository root, with the four BSFs configured in both builds:

```sh
PYTHONPATH=ports/ffmpeg python3 -m bsf.codec_metadata.check \
    "$stock_build" "$checked_build" "$link/libvive_codec_metadata.a"
```

Add `--apv-sample "$FATE_SAMPLES/apv/profile_400-10.apv"` to exercise the
three additional length-prefixed access units in FFmpeg's conformance sample.
The built-in APV sample decodes to one 16×16 10-bit monochrome frame.
