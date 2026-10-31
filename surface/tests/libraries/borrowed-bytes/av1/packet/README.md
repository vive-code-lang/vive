# Actual packet-loop receiver

**Build/integration in progress; no packet result yet.** Preserve the original
Core-team `packets.c`, its 18 media inputs and two 72-row tables in ignored
research storage. The original caller is retained byte for byte as `original.c`;
`media.json` retains the input catalogue. Both original result tables are
byte-identical and retained once as `expected.json`. The caller records packet payload bytes and nine integer
metadata fields. Its wrapper adds counters so a successful comparison cannot
accidentally bypass the Source header call.

Build matched stock, checked Core and internal Source variants from FFmpeg
8.1.1's official release and the upstream `n8.1.1` commit
`239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The exact Core-team Git base remains
requested. Keep all checkouts, builds, media and packet records ignored. Apply
the existing AV1 patch only to isolated source copies; do not edit `core/` or
the owner-held port.

Both local checked controls disable embedded local exports and use the same
external library boundary. Replace only the sized-header object in the Source
variant, retaining every other checked reader. `bridge.c` matches Source's
ordinary tag before producing the existing raw result; Source Err or an outer
trap supplies no success fields. The existing FFmpeg adapter alone writes its
caller outputs on success and checks packet completeness through its normal I/O.
Instrumentation and its checks are test scaffolding, not language/runtime costs.

Compare complete local packet records byte for byte across stock/Core/Source,
then compare status, packet counts, payload/record lengths, digest and checked
header calls against the original tables where applicable. Those tables do not
contain the original raw packet bytes, so their aggregate counts alone do not
establish an exact payload comparison. Run both seven-byte and 32,768-byte reads,
seekable/nonseekable, full/prefix/short-tail inputs. Keep timing fields out of a
functional parity claim; matched size/performance gates remain later work.

The bridge/driver retain the root project license. FFmpeg source, the AV1 port
and retained test media keep their recorded upstream terms. No media or source
archive is redistributed by this test directory.
