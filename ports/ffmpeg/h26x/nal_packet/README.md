# Common AVC-family packet splitter

[packet.vive](packet.vive) walks Annex B and length-prefixed packets, resynchronizes
embedded start codes, admits NAL records and applies the parser's recovery rules.
[capacity.vive](capacity.vive) plans the padded RBSP workspace. [storage.vive](storage.vive)
manages reuse, replacement, allocation failure and release of the workspace and
its FFmpeg buffer reference. The native adapter supplies FFmpeg storage, pointer
publication, bit readers and logging. The caller owns the original source and
keeps it live for any borrowed NAL payload.

The combined build installs the packet splitter alongside the Surface payload
extractor and NAL header decoders. The packet option can also be qualified
independently with the stock payload and header readers.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.nal_packet.build /tmp/nal-packet/link
python3 ports/ffmpeg/h26x/nal_packet/check.py "$STOCK_BUILD" /tmp/nal-packet/link/libvive_nal_packet.a "$FATE_SAMPLES/hevc/hevc-monochrome.hevc" "$FATE_SAMPLES/vvc/Hierarchical.bit"
```

Pass `--payload-library` and `--header-library` with the corresponding checked
archives to test all three substitutions in one decoder. The probe compares
5,120 calls with the four codecs, five framing modes and four storage modes,
including malformed units, retained references and teardown. Separate allocation
failures cover the record array and its position storage, followed by a retry.
With `--fate-samples "$FATE_SAMPLES"`, both binaries also run FFmpeg's official
AVC AUD, HEVC AMP and VVC hierarchical FATE references. Two raw LCEVC streams
exercise the public packet splitter and its header readers.
