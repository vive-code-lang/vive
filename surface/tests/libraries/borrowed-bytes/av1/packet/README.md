# Actual packet-loop receiver

**Internal packet receiver qualified; normal byte admission remains closed.** Preserve the original
Core-team `packets.c`, its 18 media inputs and two 72-row tables in ignored
research storage. The original caller is retained byte for byte as `original.c`;
`media.json` retains the input catalogue. Both original result tables are
byte-identical and retained once as `expected.json`. The caller records packet payload bytes and nine integer
metadata fields. Its wrapper adds counters so a successful comparison cannot
accidentally bypass the Source header call.

Run `./benchmarks/bench inputs ffmpeg` from the Vive root to fetch the pinned
FFmpeg port sources for the [packet archive builder](build_libraries.py).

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

## Qualified local execution

Receiver `ffcf5a7a` with Core tools `b9f2fff1` passes **432 actual packet
histories**: 18 media inputs × two read sizes × two seek modes × stock/Core/Source
× two distributions. All **288** checked Core/Source records match their local
stock record byte for byte, including all nine metadata fields and packet data.
Output fingerprints are retained without publishing the generated media records.
The original aggregate tables also match. Instrumentation confirms **7,600**
Source header calls, with zero traps or publication violations.

The checked archive preflight at `6e812fe2` separately passes the original 4,381
header cases through each instrumented Core/Source archive. The packet variant
uses the ordinary inline Source `header` entry; the broader six-form Source
runtime and mutation gates are separate evidence. This does not implement the
whole packet loop in Source or promote normal syntax.

[Packet receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/borrowed-byte-calls/packet-runtime.json) ·
[Archive preflight](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/borrowed-byte-calls/packet-library.json)

The Git run pins the upstream `n8.1.1` commit above; the exact Git checkout behind
the earlier Core-team table remains unconfirmed. Local complete-record equality
and matching the retained table are the supported comparisons. Timings include
test instrumentation and are not a performance result. Next measure matched
uninstrumented authoring, compiler, binary and runtime costs before normal admission.
